# HW4｜從 Git 分支到合併請求

本次從零建立 GitHub 組織和儲存庫，在本機練習分支與快轉合併，再從個人 Fork（GitHub 上保有來源關係的專案副本）送出 Pull Request（合併請求，簡稱 PR）。2026 年 12 月 11 日完成，原專案已合併 PR #1，`main` 包含 `gitbranch.md` 和 `ccckmitFork.md`。因為前一次的原專案已有個人 Fork，這次沿用練習組織，從新建的 `git-examples-web` 在 GitHub 網頁重新建立個人 Fork。

GitHub 截圖取自實作時的網頁。Git 指令與輸出在本機 VS Code 終端機重播後截圖，畫面只保留命令和結果。

[GitHub 組織](https://github.com/se-hw4-nickh2k6) · [原專案](https://github.com/se-hw4-nickh2k6/git-examples-web) · [開發分支紀錄](https://github.com/se-hw4-nickh2k6/git-examples-web/commits/developGitBranch) · [個人 Fork](https://github.com/Nickh2k6/git-examples-web-fork) · [已合併的 PR #1](https://github.com/se-hw4-nickh2k6/git-examples-web/pull/1)

## 建立組織與原專案

### 1. 開啟建立組織的入口

**操作**　登入 GitHub 後，從右上角的 `+` 選單選 `New organization`，在方案頁點 `Create a free organization`。

**原因**　GitHub 組織（organization）可以集中管理專案與成員權限。這次讓組織擁有原專案，後面再用個人帳號建立副本。

![GitHub 的新增選單包含 New organization。](../../docs/images/hw4/redo/01-organization-menu.jpg)

*GitHub 的新增選單包含 New organization。*

![方案頁左側的 Free 區塊提供 Create a free organization。](../../docs/images/hw4/redo/02-free-plan.jpg)

*方案頁左側的 Free 區塊提供 Create a free organization。*

### 2. 完成組織設定與驗證

**操作**　填入 `se-hw4-nickh2k6`，把組織歸到 `My personal account`，由帳號本人完成帳號驗證並同意條款，再按 `Next`。看到邀請成員畫面後選 `Skip this step`。

**原因**　組織名稱會成為 GitHub 網址的一部分。這次是單人練習，因此跳過邀請成員。

![組織名稱欄填入 se-hw4-nickh2k6。](../../docs/images/hw4/redo/03-organization-name.jpg)

*組織名稱欄填入 se-hw4-nickh2k6。*

![GitHub 顯示歡迎畫面及 Skip this step。](../../docs/images/hw4/redo/04-organization-created.jpg)

*GitHub 顯示歡迎畫面及 Skip this step。*

### 3. 建立公開的 git-examples-web

**操作**　進入 GitHub 的 `New repository` 表單，`Owner` 選 `se-hw4-nickh2k6`，名稱輸入 `git-examples-web`，可見性選 `Public`，打開 `Add README`，按 `Create repository`。

**原因**　Repository（儲存庫）保存專案檔案與版本歷史。公開方便查看作業，也讓個人帳號可以 Fork。開啟 `Add README` 會讓 GitHub 先建立一個可供分支使用的版本。

![Owner 是新組織，可見性為 Public，Add README 已開啟。](../../docs/images/hw4/redo/05-repository-form.jpg)

*Owner 是新組織，可見性為 Public，Add README 已開啟。*

### 4. 查到第一筆提交

**操作**　在原專案的 `Code` 頁面點 `1 Commit`，開啟 `main` 的提交歷史。

**原因**　Commit（提交）是 Git 儲存的版本。`main` 是主分支，分支可以想成會隨提交移動的標記。初始化前後的提交編號用來核對每次移動。

![main 的提交歷史顯示 GitHub 產生的第一筆 Initial commit。](../../docs/images/hw4/redo/06-initial-commit.jpg)

*main 的提交歷史顯示 GitHub 產生的第一筆 Initial commit。*

## 開分支、提交與快轉合併

### 5. 下載原專案到本機

**操作**　在練習目錄執行 `git clone`，再進入建立好的 `git-examples-web` 資料夾。

```bash
git clone https://github.com/se-hw4-nickh2k6/git-examples-web.git
cd git-examples-web
```

**原因**　Clone（複製到本機）會下載 Git 歷史和目前的檔案。Git 預設把來源網址記成 `origin`，之後可以用這個簡稱執行推送。

![git clone 從組織的 GitHub 網址下載原專案。](../../docs/images/hw4/redo/07-clone-upstream.jpg)

*git clone 從組織的 GitHub 網址下載原專案。*

### 6. 建立並切換到 developGitBranch

**操作**　執行 `git checkout -b developGitBranch`，再執行 `git branch -vv` 查看分支。

```bash
git checkout -b developGitBranch
git branch -vv
```

**原因**　`-b` 讓 Git 建立新分支並立刻切過去。從這裡開始，新增提交會推進目前的開發分支，主分支可維持原本版本。

![星號表示目前在 developGitBranch，兩條分支仍指向同一筆提交。](../../docs/images/hw4/redo/08-create-branch.jpg)

*星號表示目前在 developGitBranch，兩條分支仍指向同一筆提交。*

### 7. 新增並暫存 gitbranch.md

**操作**　在 `developGitBranch` 建立 `gitbranch.md`，寫入四行內容，包含「這個檔案在 developGitBranch 分支建立。」先用 `git status --short` 看狀態，再指定檔名執行 `git add`。

```bash
cat gitbranch.md
git status --short
git add gitbranch.md
git status --short
```

**原因**　暫存區是下一次提交的待辦清單。指定檔名可以精確選擇要納入提交的檔案。

![畫面包含檔案全文，以及 git add 前後的狀態變化。](../../docs/images/hw4/redo/09-stage-branch-file.jpg)

*畫面包含檔案全文，以及 git add 前後的狀態變化。*

### 8. 在開發分支提交

**操作**　執行 `git commit -m "add gitbranch.md"`，再用 `git log` 查最近兩筆紀錄。

```bash
git commit -m "add gitbranch.md"
git log -2 --oneline --decorate
```

**原因**　`-m` 後面是給人看的提交訊息。Git 會把暫存的檔案存成一筆新版本，並替它產生可識別的編號。

![git log 同時顯示新提交 624b38b 與仍停在 Initial commit 的 main。](../../docs/images/hw4/redo/10-commit-branch.jpg)

*git log 同時顯示新提交 624b38b 與仍停在 Initial commit 的 main。*

### 9. 把開發分支推到 GitHub

**操作**　執行 `git push origin developGitBranch`，用 `git ls-remote --heads origin` 查詢 GitHub 上的分支。

```bash
git push origin developGitBranch
git ls-remote --heads origin
```

**原因**　Push（推送）會把本機提交與分支送到遠端儲存庫。這次指定開發分支，所以遠端 `main` 還在初始版本。

![GitHub 新增 developGitBranch，而且兩條遠端分支的提交編號不同。](../../docs/images/hw4/redo/11-push-branch.jpg)

*GitHub 新增 developGitBranch，而且兩條遠端分支的提交編號不同。*

### 10. 切回準備接收變更的 main

**操作**　執行 `git checkout main`，再查目前分支最後一筆提交。

```bash
git checkout main
git log -1 --oneline --decorate
```

**原因**　`git merge 分支名稱` 會把指定分支合進目前所在的分支。要讓 `main` 接收變更，就先切到 `main`。

![切回 main 後，HEAD 和 origin/main 仍在初始提交。](../../docs/images/hw4/redo/12-checkout-main.jpg)

*切回 main 後，HEAD 和 origin/main 仍在初始提交。*

### 11. 用快轉合併更新本機 main

**操作**　在 `main` 執行 `git merge developGitBranch`，並查合併後的歷史。

```bash
git merge developGitBranch
git log -2 --oneline --decorate
```

**原因**　Fast-forward（快轉合併）是把分支標記沿原本的歷史向前移。這次 `main` 從分支建立後沒有新提交，所以 Git 直接讓 `main` 指到開發分支的最新版本。

![git merge 顯示 Fast-forward，main 移到 624b38b。](../../docs/images/hw4/redo/13-fast-forward.jpg)

*git merge 顯示 Fast-forward，main 移到 624b38b。*

### 12. 推送合併後的 main

**操作**　執行 `git push origin main`，確認遠端分支編號，再查看原專案的 `Code` 頁面。

```bash
git push origin main
git ls-remote --heads origin
```

**原因**　上一個步驟只更新本機。推送完成後，GitHub 上的 `main` 才包含 `gitbranch.md`，這也會成為後面 Fork 的起點。

![推送結果顯示 GitHub 的 main 從 7ba5adf 移到 624b38b。](../../docs/images/hw4/redo/14-push-main.jpg)

*推送結果顯示 GitHub 的 main 從 7ba5adf 移到 624b38b。*

![GitHub 原專案的 main 已列出 gitbranch.md。](../../docs/images/hw4/redo/14b-remote-main.jpg)

*GitHub 原專案的 main 已列出 gitbranch.md。*

## 建立個人 Fork 並提交變更

### 13. 設定個人 Fork

**操作**　在原專案選 `Fork`，把 `Owner` 設為 `Nickh2k6`，名稱填 `git-examples-web-fork`，保留 `Copy the main branch only`。

**原因**　Fork 是 GitHub 上另一份有自己網址的儲存庫，GitHub 會保留它和原專案的關係。這次從原專案最新的 `main` 開始，只需要複製預設分支。

![GitHub 的 Fork 表單顯示個人帳號、專案名稱與只複製 main 的選項。](../../docs/images/hw4/redo/15-fork-form.jpg)

*GitHub 的 Fork 表單顯示個人帳號、專案名稱與只複製 main 的選項。*

### 14. 在網頁建立副本並確認來源

**操作**　等 GitHub 顯示名稱可用後，按 `Create fork`。GitHub 先顯示 `Forking`，完成後會開啟副本的專案頁。若送出後仍停留在表單，可先從原專案的 `View existing forks` 查有沒有新副本，再判斷是否需要重試。

**原因**　GitHub 需要時間準備副本。先查 Fork 清單或個人專案頁，可以分辨建立進行中、已經完成，以及此帳號已經有同一來源的 Fork。GitHub 會把已有 Fork 的擁有者標為 `fork already exists`。

![先前練習的原專案已有個人 Fork，GitHub 在擁有者選單顯示 fork already exists。](../../docs/images/hw4/redo/16a-create-fork.jpg)

*先前練習的原專案已有個人 Fork，GitHub 在擁有者選單顯示 fork already exists。*

![重新練習時，在網頁送出後開啟個人 Fork。頁首列出來源，main 顯示已與原專案同步。](../../docs/images/hw4/redo/16b-fork-created.jpg)

*重新練習時，在網頁送出後開啟個人 Fork。頁首列出來源，main 顯示已與原專案同步。*

### 15. 下載 Fork 並辨認 origin

**操作**　回到放置練習專案的上層目錄，以個人 Fork 的網址執行 `git clone`，進到新資料夾後，執行 `git remote -v` 和 `git log -1`。

```bash
cd ..
git clone https://github.com/Nickh2k6/git-examples-web-fork.git
cd git-examples-web-fork
git remote -v
git log -1 --oneline --decorate
```

**原因**　本機有兩個專案資料夾，各自的 `origin` 指向當初下載的網址。先查網址，才能確認下一次推送會進到個人副本。

![git clone 使用的是個人帳號底下的 Fork 網址。](../../docs/images/hw4/redo/17-clone-fork.jpg)

*git clone 使用的是個人帳號底下的 Fork 網址。*

![git remote -v 顯示讀取與推送都指向個人 Fork，提交起點是 624b38b。](../../docs/images/hw4/redo/18-check-fork-origin.jpg)

*git remote -v 顯示讀取與推送都指向個人 Fork，提交起點是 624b38b。*

### 16. 新增並提交 ccckmitFork.md

**操作**　在個人 Fork 的本機資料夾新增 `ccckmitFork.md`，寫入四行 Fork 練習說明，在 `main` 上暫存並提交。

```bash
cat ccckmitFork.md
git add ccckmitFork.md
git status --short
git commit -m "add ccckmitFork.md"
git log -2 --oneline --decorate
```

**原因**　這筆提交用來模擬從個人副本提出一個可以獨立檢查的變更。檔名沿用原作業的拼法。

![終端機列出檔案內容、暫存狀態與新提交 da7dce7。](../../docs/images/hw4/redo/19-commit-fork.jpg)

*終端機列出檔案內容、暫存狀態與新提交 da7dce7。*

### 17. 把新的提交推到個人 Fork

**操作**　在 Fork 的資料夾執行 `git push origin main`，接著查詢這個遠端的 `main`。

```bash
git push origin main
git ls-remote --heads origin
```

**原因**　GitHub 要能比較兩個遠端分支，必須先收到 Fork 上的新提交。兩個資料夾的指令雖然都寫 `origin`，它們各自對應不同的專案網址。

![推送目的地為個人 Fork，遠端分支清單回傳 da7dce7 的完整編號。](../../docs/images/hw4/redo/20-push-fork.jpg)

*推送目的地為個人 Fork，遠端分支清單回傳 da7dce7 的完整編號。*

## 提出、檢查與合併 PR

### 18. 確認合併請求的方向

**操作**　在 GitHub 比較兩個專案的分支。`base repository` 選 `se-hw4-nickh2k6/git-examples-web`、`base` 選 `main`，`head repository` 選 `Nickh2k6/git-examples-web-fork`、`compare` 選 `main`。

**原因**　Pull request（合併請求，簡稱 PR）是請目標專案接收並檢查一組變更。`base` 是接收變更的一方，`head` 是送出變更的一方。

![比較頁上方列出原專案和個人 Fork，兩邊選的分支皆為 main。](../../docs/images/hw4/redo/21a-pr-branches.jpg)

*比較頁上方列出原專案和個人 Fork，兩邊選的分支皆為 main。*

![比較表單填上 PR 標題及新增檔案的說明。](../../docs/images/hw4/redo/21-pr-compare.jpg)

*比較表單填上 PR 標題及新增檔案的說明。*

### 19. 送出第 1 號合併請求

**操作**　標題填 `add ccckmitFork.md`，描述交代新增的檔案及它要送到哪裡，按 `Create pull request`。

**原因**　標題和描述讓讀者在查看檔案差異前就知道改了什麼。開啟 PR 會建立可供檢查的紀錄，原專案的 `main` 要等到合併才會更新。

![第 1 號 PR 已開啟，頁首寫出來源、目標和提交數。](../../docs/images/hw4/redo/22-pr-open.jpg)

*第 1 號 PR 已開啟，頁首寫出來源、目標和提交數。*

### 20. 檢查 PR 涉及哪些檔案

**操作**　在 PR 點 `Files changed`，對照檔名、行數和檔案內容。

**原因**　檔案差異（diff）顯示哪些行會新增或刪除。檢查能確認這次 PR 只包含預期的練習檔案。

![Files changed 顯示唯一一個檔案與綠色新增行。](../../docs/images/hw4/redo/23-pr-files.jpg)

*Files changed 顯示唯一一個檔案與綠色新增行。*

### 21. 用合併提交完成 PR

**操作**　回到 PR 的 `Conversation`，看到 `No conflicts with base branch` 後按 `Merge pull request`。保留預設的合併提交訊息，再按 `Confirm merge`。

**原因**　GitHub 這次採用建立合併提交的方式，把原專案和 Fork 的提交歷史接在同一筆紀錄上。合併確認後，原專案的 `main` 會指向這筆新提交。

![GitHub 顯示合併提交訊息及 Confirm merge 按鈕。](../../docs/images/hw4/redo/24a-pr-confirm.jpg)

*GitHub 顯示合併提交訊息及 Confirm merge 按鈕。*

![GitHub 顯示 Merged，並列出合併提交 8825adf。](../../docs/images/hw4/redo/24b-pr-merged.jpg)

*GitHub 顯示 Merged，並列出合併提交 8825adf。*

### 22. 同步本機並查核最終結果

**操作**　回到原專案的本機 `git-examples-web` 資料夾，先拉回 GitHub 的 `main`，再查提交圖、父提交與檔案清單。

```bash
git pull --ff-only origin main
git log --graph --oneline --decorate --all
git show -s --format='%h %p %s' HEAD
git ls-tree --name-only HEAD
```

**原因**　父提交是某筆提交直接接續的舊版本。`git show` 的 `%p` 會列出父提交的短編號，讓我們檢查 GitHub 實際用了哪種合併方式。

![同步後的 Git 歷史顯示合併提交、兩個父提交及最終檔案清單。](../../docs/images/hw4/redo/25-verify-merge.jpg)

*同步後的 Git 歷史顯示合併提交、兩個父提交及最終檔案清單。*

![GitHub 原專案 main 的檔案清單包含兩個練習檔案。](../../docs/images/hw4/redo/26-final-files.jpg)

*GitHub 原專案 main 的檔案清單包含兩個練習檔案。*

## 提交對照

| 提交 | 訊息 | 結果 |
| --- | --- | --- |
| [`7ba5adf`](https://github.com/se-hw4-nickh2k6/git-examples-web/commit/7ba5adf) | `Initial commit` | GitHub 初始化原專案並加入 README。 |
| [`624b38b`](https://github.com/se-hw4-nickh2k6/git-examples-web/commit/624b38b) | `add gitbranch.md` | 在 developGitBranch 提交，之後 main 快轉到這裡。 |
| [`da7dce7`](https://github.com/se-hw4-nickh2k6/git-examples-web/commit/da7dce7) | `add ccckmitFork.md` | 在個人 Fork 的 main 提交，再透過 PR 送回原專案。 |
| [`8825adf`](https://github.com/se-hw4-nickh2k6/git-examples-web/commit/8825adf) | `Merge pull request #1` | GitHub 建立合併提交並更新原專案的 main。 |

本機合併時，`main` 直接移到已存在的 `624b38b`，因此當時只有兩筆提交。GitHub 合併 PR 時選擇建立合併提交，`main` 新增了 `8825adf`，因此可以從提交歷史看出它接上了哪兩個版本。

[GitHub 說明｜在網頁建立 Fork](https://docs.github.com/en/pull-requests/how-tos/work-with-forks/fork-a-repo?tool=webui)
