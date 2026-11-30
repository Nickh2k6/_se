"""
把 hw9 書中的程式碼整理成 Google Colab 筆記本（.ipynb）。

規則：
- 標題是「程式 X-Y」「C.3 完整程式碼」等可執行段落底下的 python 區塊 → 程式碼儲存格
- 緊接在程式後面的 text 區塊 → 「預期輸出」說明
- 其他 python 區塊（概念示意的片段）→ 以 markdown 顯示，不執行
- 附錄 D 的「練習 N-x」解答 → 放到第 N 章筆記本的最後面

用法：python build_notebooks.py        （在任何目錄執行皆可）
"""

import ast
import re
from pathlib import Path

import nbformat
from nbformat.v4 import new_code_cell, new_markdown_cell, new_notebook

BOOK_DIR = Path(__file__).resolve().parent.parent
OUT_DIR = Path(__file__).resolve().parent / "notebooks"

CHAPTERS = [f"ch{n:02d}" for n in range(12)]

# 可以執行的段落標題
RUNNABLE_HEADING = re.compile(r"^#{2,4} (程式 [0-9A-Z]+-\d+|C\.3 完整程式碼|【動手做】)")
EXERCISE_HEADING = re.compile(r"^#{2,4} 練習 (\d+)-")

# 第 5～7 章：書中先示範真的 API，後面才寫 mock。沒有 API key 的讀者從上到下執行會遇到
# 「llm 還沒定義」，所以把 mock 的定義（到開關那一行為止）先複製一份，放在第一次用到的程式前面。
EARLY_MOCK = {
    "ch05": ("程式 5-6", "程式 5-3"),
    "ch06": ("程式 6-5", "程式 6-4"),
    "ch07": ("程式 7-3", "程式 7-2"),
}

# 附錄 D 有些解答用到「前一章」才有的名稱，執行前先從那一章的程式複製定義過來
EXERCISE_PREREQ = {
    "練習 6-3": ("ch05", ["TOOL_PROMPT"], []),
    "練習 7-3": ("ch05", ["TOOL_PROMPT", "parse_json_reply", "tool_result_message", "call_llm", "mock_llm"],
                 ["llm = mock_llm if USE_MOCK else call_llm"]),
}

# 附錄 D 有些解答是「把某一行換成另一行」：(要改的函式, 第幾個區塊是舊的, 第幾個是新的)
EXERCISE_PATCH = {
    "練習 8-2": ("run_agent", 0, 1),
}

# 在 Colab 以外（本機 Jupyter）執行時，提供 google.colab.userdata 的替代品
COLAB_SHIM = '''# 【本機執行用】在 Colab 上這格什麼都不做；在本機 Jupyter 上，改從環境變數 GEMINI_API_KEY 讀金鑰
import os, sys, types as _pytypes
try:
    import google.colab  # noqa: F401
except ImportError:
    _colab = _pytypes.ModuleType("google.colab")
    _colab.userdata = _pytypes.SimpleNamespace(get=lambda name: os.environ[name])
    sys.modules["google.colab"] = _colab'''


def parse_markdown(path):
    """把 markdown 拆成 [(heading, lang, code), ...] 與章名"""
    blocks = []
    title = None
    heading = ""
    fence = None
    lang = ""
    buf = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if fence is None:
            m = re.match(r"^(`{3,})(.*)$", line)
            if m:
                fence, lang, buf = m.group(1), m.group(2).strip(), []
            elif line.startswith("#"):
                heading = line
                if title is None and line.startswith("# "):
                    title = line[2:].strip()
        else:
            if line.strip() == fence:
                blocks.append((heading, lang, "\n".join(buf)))
                fence = None
            else:
                buf.append(line)
    return title, blocks


def heading_text(heading):
    return heading.lstrip("#").strip()


def blocks_to_cells(blocks, source_name):
    """把區塊轉成筆記本的儲存格"""
    cells = []
    last_heading = None
    last_was_code = False
    for heading, lang, code in blocks:
        if lang == "python-note":
            cells.append(new_markdown_cell(heading.lstrip("# ").strip() and heading[5:]))
            last_heading = None
            continue
        if lang == "python-extra":
            cells.append(new_code_cell(code))
            last_was_code = False
            continue
        runnable = bool(RUNNABLE_HEADING.match(heading)) or bool(EXERCISE_HEADING.match(heading))
        if lang == "python" and runnable:
            if heading != last_heading:
                level = "###" if not heading.startswith("# ") else "##"
                cells.append(new_markdown_cell(f"{level} {heading_text(heading)}"))
                last_heading = heading
            cells.append(new_code_cell(code))
            last_was_code = True
        elif lang == "text" and last_was_code and heading == last_heading:
            cells.append(new_markdown_cell("**預期輸出（書中範例，實際內容可能不同）：**\n\n```text\n" + code + "\n```"))
            last_was_code = False
        elif lang == "python":
            # 概念示意片段：顯示但不執行
            cells.append(new_markdown_cell(
                f"#### {heading_text(heading)}（書中示意片段，不需執行）\n\n```python\n{code}\n```"
            ))
            last_heading = heading
            last_was_code = False
        else:
            last_was_code = False
    return cells


def add_early_mock(blocks, source, before):
    """複製 source 段落裡 mock 的定義，插在 before 段落前面"""
    code = next(c for h, lang, c in blocks if lang == "python" and heading_text(h).startswith(source))
    lines = []
    for line in code.splitlines():
        lines.append(line)
        if re.match(r"^llm(_tools)? = ", line):
            break
    note = (
        f"### 【筆記本補充】先定義 mock（內容同{source}）\n\n"
        f"書中的 mock 寫在{source}，但{before}就會用到。為了讓 `USE_MOCK = True` 時也能從上到下執行，"
        f"這裡先放一份相同的定義；有 API key 時這格只會把開關設回真的 API，不影響結果。"
    )
    out = []
    inserted = False
    for block in blocks:
        if not inserted and block[1] == "python" and heading_text(block[0]).startswith(before):
            out.append(("#### " + note, "python-note", ""))
            out.append(("#### 【筆記本補充】", "python-extra", "\n".join(lines)))
            inserted = True
        out.append(block)
    return out


def runnable_code(name):
    """某一章所有可執行的 python 程式（依出現順序）"""
    _, blocks = parse_markdown(BOOK_DIR / f"{name}.md")
    return [c for h, lang, c in blocks if lang == "python" and RUNNABLE_HEADING.match(h)]


def extract_definitions(codes, names):
    """從多段程式中找出最後一次定義 names 的原始碼（函式或變數指定）"""
    found = {}
    for code in codes:
        clean = "\n".join("" if l.lstrip().startswith("!") else l for l in code.splitlines())
        for node in ast.parse(clean).body:
            if isinstance(node, (ast.FunctionDef, ast.Assign)):
                if isinstance(node, ast.FunctionDef):
                    target = node.name
                else:
                    target = getattr(node.targets[0], "id", None)
                if target in names:
                    found[target] = ast.get_source_segment(clean, node)
    return [found[n] for n in names]


def exercise_cells(blocks, chapter_cells):
    """附錄 D 的解答：補上前置定義、把「換行」型的解答套進函式"""
    cells = []
    by_heading = {}
    for block in blocks:
        by_heading.setdefault(heading_text(block[0]), []).append(block)
    for title, group in by_heading.items():
        if title in EXERCISE_PREREQ:
            source, names, extra = EXERCISE_PREREQ[title]
            code = "\n\n\n".join(extract_definitions(runnable_code(source), names) + extra)
            cells.append(new_markdown_cell(
                f"### {title}\n\n#### 【筆記本補充】這題用到第 {int(source[2:])} 章的 "
                + "、".join(f"`{n}`" for n in names) + "，先把它們的定義搬過來"
            ))
            cells.append(new_code_cell(code))
        if title in EXERCISE_PATCH:
            func, old_i, new_i = EXERCISE_PATCH[title]
            pys = [b for b in group if b[1] == "python"]
            old, new = pys[old_i][2], pys[new_i][2]
            base = next(c.source for c in reversed(chapter_cells)
                        if c.cell_type == "code" and f"def {func}(" in c.source)
            func_src = extract_definitions([base], [func])[0]
            assert func_src.count(old) == 1, (title, old)
            cells.append(new_markdown_cell(
                f"### {title}\n\n#### 【筆記本補充】把 `{func}()` 裡的\n\n```python\n{old}\n```\n\n"
                f"換成\n\n```python\n{new}\n```\n\n下面這格就是改好的完整函式。"
            ))
            cells.append(new_code_cell(func_src.replace(old, new)))
            # 剩下的區塊（例如計算費用的程式）照常加入
            rest = [b for b in group if b not in (pys[old_i], pys[new_i])]
            cells += blocks_to_cells(rest, "appendix-d")
            continue
        cells += blocks_to_cells(group, "appendix-d")
    return cells


def chapter_notebook(name, exercises):
    title, blocks = parse_markdown(BOOK_DIR / f"{name}.md")
    intro = (
        f"# {title}\n\n"
        f"本筆記本收錄書中 [`{name}.md`](../../{name}.md) 的所有程式，由 `code/build_notebooks.py` 自動產生。\n\n"
        "- 在 Google Colab 執行：左側 🔑 密鑰新增 `GEMINI_API_KEY`，從上到下依序執行。\n"
        "- 沒有 API key：第 5 章起把「準備環境」那格的 `USE_MOCK = False` 改成 `True`；"
        "第 2、3 章與第 4 章前半需要真的 API。\n"
        "- 在本機 Jupyter 執行：先 `export GEMINI_API_KEY=...`，第一格會自動代替 Colab 的密鑰功能。"
    )
    if name in EARLY_MOCK:
        blocks = add_early_mock(blocks, *EARLY_MOCK[name])
    cells = [new_markdown_cell(intro), new_code_cell(COLAB_SHIM)]
    cells += blocks_to_cells(blocks, name)
    if exercises:
        cells.append(new_markdown_cell(
            "## 練習題解答（附錄 D）\n\n"
            "以下解答接在本章程式後面執行；有些是「把某個函式改成這樣」，執行後會覆蓋本章的版本。"
        ))
        cells += exercise_cells(exercises, cells)
    return cells


def save(cells, filename):
    nb = new_notebook(cells=cells)
    nb.metadata["kernelspec"] = {"name": "python3", "display_name": "Python 3", "language": "python"}
    nb.metadata["language_info"] = {"name": "python"}
    nb.metadata["colab"] = {"provenance": []}
    OUT_DIR.mkdir(exist_ok=True)
    nbformat.write(nb, OUT_DIR / filename)
    code_cells = sum(1 for c in cells if c.cell_type == "code")
    print(f"{filename}: {code_cells} 個程式碼儲存格")


def main():
    # 附錄 D：依「練習 N-x」分配到各章
    _, d_blocks = parse_markdown(BOOK_DIR / "appendix-d.md")
    exercises = {}
    for block in d_blocks:
        m = EXERCISE_HEADING.match(block[0])
        if m:
            exercises.setdefault(int(m.group(1)), []).append(block)

    for n, name in enumerate(CHAPTERS):
        save(chapter_notebook(name, exercises.get(n, [])), f"{name}.ipynb")

    for name, filename in [("appendix-b", "appendix-b.ipynb"), ("appendix-c", "appendix-c.ipynb")]:
        title, blocks = parse_markdown(BOOK_DIR / f"{name}.md")
        intro = f"# {title}\n\n本筆記本收錄書中 [`{name}.md`](../../{name}.md) 的程式，由 `code/build_notebooks.py` 自動產生。"
        save([new_markdown_cell(intro), new_code_cell(COLAB_SHIM)] + blocks_to_cells(blocks, name), filename)

    build_local_agent()


LOCAL_HEADER = '''"""
校園小助理 Agent（最終版）—— 本機執行版

由 build_notebooks.py 從書中附錄 C 自動產生，和書中程式只差這三處：
1. 拿掉 Colab 專用的 !pip 指令（請先 pip install -r requirements.txt）
2. 金鑰改從環境變數 GEMINI_API_KEY 讀取（Colab 上才用 userdata）
3. 沒有設定 GEMINI_API_KEY 時，自動使用 mock（USE_MOCK = True）

用法：
    export GEMINI_API_KEY=你的金鑰   # 不設定就用 mock
    python campus_agent.py
"""
import os
'''


def build_local_agent():
    """把附錄 C 的完整程式轉成可以在本機執行的 campus_agent.py"""
    _, blocks = parse_markdown(BOOK_DIR / "appendix-c.md")
    code = next(c for h, lang, c in blocks if lang == "python" and RUNNABLE_HEADING.match(h))
    replacements = [
        ("!pip install -q -U google-genai\n", ""),
        ("from google.colab import userdata\n", ""),
        ("USE_MOCK = False", 'USE_MOCK = not os.environ.get("GEMINI_API_KEY")'),
        ('api_key = userdata.get("GEMINI_API_KEY")', 'api_key = os.environ["GEMINI_API_KEY"]'),
    ]
    for old, new in replacements:
        assert code.count(old) == 1, old
        code = code.replace(old, new)
    out = Path(__file__).resolve().parent / "campus_agent.py"
    out.write_text(LOCAL_HEADER + "\n" + code + "\n", encoding="utf-8")
    print(f"{out.name}: {len(code.splitlines())} 行")


if __name__ == "__main__":
    main()
