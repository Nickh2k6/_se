"""
測試用的「假 Gemini 伺服器」：由 test_notebooks.py 在筆記本裡執行（fake 模式）。

把 google-genai 的 Client 與 requests.post 換成不連網的版本，回傳「真的 SDK 型別」組成的回應，
用來檢查書中 call_llm()、call_llm_tools()、gemini_rest() 這些真正呼叫 API 的程式寫法是否正確。
模型的「判斷」借用筆記本裡已經定義好的 mock_next_action()（第 5 章起才有），沒有的話用簡單規則。
"""

import json as _json

import requests as _requests
from google import genai as _ggenai
from google.genai import types as _gtypes

_WEEKDAYS = ["星期一", "星期二", "星期三", "星期四", "星期五", "星期六", "星期日"]
FAKE_CALLS = []  # 每次呼叫收到的 (contents, config)，方便除錯


def _to_contents(contents):
    if isinstance(contents, str):
        return [_gtypes.Content(role="user", parts=[_gtypes.Part(text=contents)])]
    out = []
    for c in contents:
        out.append(c if isinstance(c, _gtypes.Content) else _gtypes.Content.model_validate(c))
    return out


def _question_and_used(contents):
    """找出使用者原本的問題，以及之後已經拿到的工具結果（同時支援手刻版的 [工具結果] 文字）"""
    question, q_index = "", 0
    for i in range(len(contents) - 1, -1, -1):
        texts = [p.text for p in contents[i].parts or [] if p.text]
        if contents[i].role == "user" and texts and not texts[0].startswith("[工具結果]"):
            question, q_index = texts[0], i
            break
    used = {}
    for c in contents[q_index + 1:]:
        for p in c.parts or []:
            if p.function_response is not None:
                used[p.function_response.name] = str(p.function_response.response.get("result", ""))
            elif p.text and p.text.startswith("[工具結果] "):
                body = p.text[len("[工具結果] "):]
                used[body.split("(")[0]] = body.split(" → ", 1)[1] if " → " in body else ""
    return question, used


def _next_action(question, used):
    brain = globals().get("mock_next_action")
    if brain is not None:
        return brain(question, used)
    if used:
        return {"answer": "（fake）根據工具結果回答。"}
    return {"answer": "（fake）你好，我是假的 Gemini。"}


def _intent(question):
    day = next((d for d in _WEEKDAYS if d in question), None)
    if any(k in question for k in ["幾點", "幾號", "日期"]):
        return {"intent": "time", "day": None, "reply": "我幫你查現在的時間。"}
    if "課" in question:
        return {"intent": "schedule", "day": day, "reply": "我幫你查課表。"}
    if "天氣" in question or "雨" in question:
        return {"intent": "weather", "day": day, "reply": "我幫你查天氣。"}
    return {"intent": "chat", "day": day, "reply": "（fake）我很好，謝謝！"}


def _response(parts, prompt_tokens):
    out_tokens = 20 + 5 * len(parts)
    return _gtypes.GenerateContentResponse(
        candidates=[_gtypes.Candidate(
            content=_gtypes.Content(role="model", parts=parts),
            finish_reason=_gtypes.FinishReason.STOP,
            index=0,
        )],
        usage_metadata=_gtypes.GenerateContentResponseUsageMetadata(
            prompt_token_count=prompt_tokens,
            candidates_token_count=out_tokens,
            total_token_count=prompt_tokens + out_tokens,
        ),
        model_version="fake-gemini",
    )


class _FakeModels:
    def generate_content(self, model, contents, config=None):
        assert isinstance(model, str) and model, "model 名稱必須是字串"
        contents = _to_contents(contents)
        FAKE_CALLS.append((contents, config))
        # 簡單檢查：Gemini 規定 user / model 要交替出現，而且 function_call 之後要接 function_response
        for prev, cur in zip(contents, contents[1:]):
            if any(p.function_call for p in prev.parts or []):
                assert any(p.function_response for p in cur.parts or []), "function_call 後面必須接 function_response"
        system = ""
        if config is not None and config.system_instruction:
            system = config.system_instruction if isinstance(config.system_instruction, str) else str(config.system_instruction)
        prompt_tokens = 50 + sum(len(str(c.model_dump(exclude_none=True))) // 4 for c in contents)
        question, used = _question_and_used(contents)

        if config is not None and config.tools:
            declared = {d.name for t in config.tools for d in (t.function_declarations or [])}
            action = _next_action(question, used)
            if "tool" in action:
                assert action["tool"] in declared, f"工具 {action['tool']} 沒有出現在 tools 宣告裡"
                parts = [
                    _gtypes.Part(text="（fake）我需要先用工具。"),
                    _gtypes.Part(
                        function_call=_gtypes.FunctionCall(name=action["tool"], args=action["args"]),
                        thought_signature=b"fake-signature",
                    ),
                ]
                return _response(parts, prompt_tokens)
            return _response([_gtypes.Part(text=action["answer"])], prompt_tokens)

        json_mode = config is not None and config.response_mime_type == "application/json"
        if '"tool"' in system:
            text = _json.dumps(_next_action(question, used), ensure_ascii=False)
        elif json_mode or "JSON" in system:
            text = _json.dumps(_intent(question), ensure_ascii=False)
        else:
            text = f"（fake）你說的是：「{question}」"
        return _response([_gtypes.Part(text=text)], prompt_tokens)


class FakeClient:
    def __init__(self, api_key=None, **kwargs):
        assert api_key, "需要 api_key"
        self.models = _FakeModels()


class _FakeHTTPResponse:
    def __init__(self, data):
        self.status_code = 200
        self._data = data

    def json(self):
        return self._data

    def raise_for_status(self):
        pass


def _fake_post(url, headers=None, json=None, **kwargs):
    assert "generativelanguage.googleapis.com" in url and ":generateContent" in url
    assert headers and headers.get("x-goog-api-key"), "標頭要有 x-goog-api-key"
    limit = (json or {}).get("generationConfig", {}).get("maxOutputTokens", 1024)
    reason = "MAX_TOKENS" if limit <= 10 else "STOP"
    return _FakeHTTPResponse({
        "candidates": [{
            "content": {"parts": [{"text": "（fake）API 是讓程式彼此溝通的介面。"}], "role": "model"},
            "finishReason": reason,
            "index": 0,
        }],
        "usageMetadata": {"promptTokenCount": 9, "candidatesTokenCount": 31, "totalTokenCount": 40},
        "modelVersion": "fake-gemini",
        "responseId": "fake",
    })


_ggenai.Client = FakeClient
_requests.post = _fake_post
