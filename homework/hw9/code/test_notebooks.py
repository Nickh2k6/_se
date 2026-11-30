"""
在本機把 notebooks/ 裡的筆記本全部執行一次，確認書中的程式可以跑。

兩種模式：
  mock  ：把 USE_MOCK 改成 True，用書中的 mock LLM 執行（不需要 API key）。
          只能靠真的 API 執行的儲存格會略過。
  fake  ：USE_MOCK 維持 False，但把 Gemini 的 SDK 與 REST 換成本檔的「假伺服器」，
          檢查 call_llm()、call_llm_tools() 這些「真的 API 路徑」的程式寫法沒有錯
          （使用真的 google-genai 型別建立回應，只是不連網）。

用法：
  python test_notebooks.py            # 兩種模式都跑
  python test_notebooks.py mock ch07  # 只跑 mock 模式的第 7 章
"""

import os
import sys
import tempfile
from pathlib import Path

import nbformat
from nbclient import NotebookClient
from nbclient.exceptions import CellExecutionError

NB_DIR = Path(__file__).resolve().parent / "notebooks"
FAKE_SERVER = Path(__file__).resolve().parent / "fake_gemini.py"

# 需要真的 API 才能執行的儲存格（用儲存格開頭的文字辨識）
REQUIRES_API = {
    "ch00": ["from google.colab import userdata\n\n# 從密鑰讀出暱稱"],   # 練習 0-1 需要另一個密鑰
    "ch02": ["*"],
    "ch03": ["!pip install", "# 第 1 次呼叫", "# 建立對話紀錄", "def chat():", "reply = call_llm"],
    "ch04": ["*"],   # 4-1～4-6 都要呼叫 API，4-7 又用到它們定義的 prompt；改由 fake 模式整章驗證
    "ch06": ["response = client.models.generate_content(", "def call_llm_tools("],
    "ch11": ["*"],
}

# fake 模式也無法執行的儲存格
FAKE_SKIP = {
    "ch00": ["from google.colab import userdata\n\n# 從密鑰讀出暱稱"],   # 需要另外設定 MY_NICKNAME 密鑰
    "ch11": ["*"],   # LangChain 會自己連線 Gemini，無法用假伺服器取代
}

# 會呼叫 input() 的章節：依序回答的內容
SCRIPTED_INPUT = {
    "ch03": ["我是小明，這學期修了 5 門課", "我剛剛說我修了幾門課？", "exit"],
    "ch09": ["n", "y", "n", "y", "n", "y", "n", "y", "n", "y"],
    "ch10": ["我叫小明，我是資工系的學生", "請假要怎麼辦？", "明天有什麼課？", "exit",
             "y", "n", "y", "n"],
    "appendix-c": ["你好", "明天有什麼課？", "exit"],
}


def should_skip(name, source, mode):
    rules = (REQUIRES_API if mode == "mock" else FAKE_SKIP).get(name, [])
    return "*" in rules or any(source.startswith(r) for r in rules)


def prepare(name, mode):
    nb = nbformat.read(NB_DIR / f"{name}.ipynb", as_version=4)
    answers = SCRIPTED_INPUT.get(name, []) * 5
    setup = [
        "import builtins, os",
        f"_answers = iter({answers!r})",
        "def _fake_input(prompt=''):",
        "    value = next(_answers, 'exit')",
        "    print(prompt + value)",
        "    return value",
        "input = _fake_input",
        # 只是讓 genai.Client(...) 建得起來；mock 模式不會真的連線
        "os.environ['GEMINI_API_KEY'] = 'fake-key-for-testing'",
    ]
    if mode == "fake":
        setup += [
            f"exec(open({str(FAKE_SERVER)!r}, encoding='utf-8').read())",
        ]
    cells = [nbformat.v4.new_code_cell("\n".join(setup))]
    skipped = 0
    for cell in nb.cells:
        if cell.cell_type != "code":
            continue
        if should_skip(name, cell.source, mode):
            skipped += 1
            continue
        if mode == "mock":
            cell.source = cell.source.replace("USE_MOCK = False", "USE_MOCK = True")
        # !pip 這種系統指令在測試時不需要（套件已經裝好）
        cell.source = "\n".join(
            line for line in cell.source.splitlines() if not line.lstrip().startswith("!pip")
        )
        cells.append(cell)
    nb.cells = cells
    return nb, skipped


def run(name, mode):
    nb, skipped = prepare(name, mode)
    with tempfile.TemporaryDirectory() as tmp:  # 第 10 章會寫記憶檔，放在暫存資料夾
        client = NotebookClient(nb, timeout=120, kernel_name="python3", resources={"metadata": {"path": tmp}})
        try:
            client.execute()
            status, detail = "OK", ""
        except CellExecutionError as e:
            status, detail = "FAIL", str(e)[-3000:]
    executed = sum(1 for c in nb.cells if c.cell_type == "code") - 1
    print(f"[{mode}] {name}: {status}（執行 {executed} 格，略過 {skipped} 格）")
    if detail:
        print(detail)
    return status == "OK", nb


def run_local_agent():
    """用 mock 執行本機版 campus_agent.py，模擬一段聊天"""
    import subprocess
    script = Path(__file__).resolve().parent / "campus_agent.py"
    chat = "記住：我叫小明\n明天有什麼課？要帶傘嗎？\n幫我看看最新的校園公告\nn\nexit\n"
    env = {k: v for k, v in os.environ.items() if k != "GEMINI_API_KEY"}
    with tempfile.TemporaryDirectory() as tmp:
        proc = subprocess.run([sys.executable, str(script)], input=chat, capture_output=True,
                              text=True, cwd=tmp, env=env, timeout=60)
    ok = proc.returncode == 0 and "已取消" in proc.stdout and "掰掰" in proc.stdout
    print(f"[mock] campus_agent.py: {'OK' if ok else 'FAIL'}")
    if not ok:
        print(proc.stdout[-2000:], proc.stderr[-2000:])
    return ok


def main():
    args = sys.argv[1:]
    modes = [a for a in args if a in ("mock", "fake")] or ["mock", "fake"]
    names = [a for a in args if a not in ("mock", "fake")] or sorted(p.stem for p in NB_DIR.glob("*.ipynb"))
    results = [run(n, m)[0] for m in modes for n in names]
    if not sys.argv[1:]:
        results.append(run_local_agent())
    print(f"\n通過 {sum(results)} / {len(results)}")
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()
