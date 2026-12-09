# HW5｜用 Docker Compose 建置課堂留言板

## 1. 專案架構與內容

課堂留言板可以新增留言、顯示最近 20 筆留言。系統由三個分工明確的服務組成，各自在自己的容器執行。這份作業用同一個系統練習建置映像檔、啟動多個容器、查看容器之間的通訊，以及用 Docker volume 保存資料。

```text
你的電腦
瀏覽器  http://127.0.0.1:8080
  │
  ▼
Nginx（nginx:80） ──── 首頁請求 ───────► HTML、CSS、JavaScript
  │                    /api/ 的請求
  │ web 網路
  ▼
Python（api:8000）
  │ data 網路          SQL 查詢或寫入
  ▼
PostgreSQL（db:5432）──────────────────► postgres_data volume
```

| Compose 服務 | 執行方式 | 負責什麼 |
| --- | --- | --- |
| `nginx` | 使用 `nginx:1.28-alpine` 映像檔 | 當網頁伺服器，提供 HTML、CSS 和 JavaScript。也當**反向代理**，接收瀏覽器的 `/api/` 請求、轉送給 Python，再把回應交給瀏覽器。 |
| `api` | 依本專案的 Dockerfile 建置，以 Python 3.12 執行 | 提供 **API**，也就是前端可以呼叫的網址。接收留言、驗證內容、透過 Psycopg 驅動程式執行資料庫查詢。 |
| `db` | 使用 `postgres:17-bookworm` 映像檔 | 執行 PostgreSQL 資料庫，保存留言內容和建立時間。 |

開啟首頁時，Nginx 直接傳回網頁檔案。網頁接著用 `GET /api/messages` 要求留言列表。送出表單時，網頁用 `POST /api/messages` 把留言交給 Python。Python 將文字存好後回傳成功結果，網頁再更新列表。

### 檔案配置

```text
hw5/
├── README.md               教學、操作步驟與預期結果
├── Dockerfile              Python 後端映像檔的建置規則
├── docker-compose.yml      三個服務、網路、掛載與健康檢查的設定
├── .dockerignore           控制建置映像檔時可取用的專案檔案
├── app.py                  Python 留言 API
├── requirements.txt        Psycopg 依賴與版本
├── db/
│   └── init.sql            第一次建立資料庫時執行的建表指令
├── nginx/
│   └── default.conf        網頁路徑、API 轉送與請求大小設定
└── web/
    ├── index.html          留言表單和留言列表
    ├── style.css           網頁版面與樣式
    └── app.js              送出留言與更新列表
```

## 2. Docker 在這個專案裡做了什麼

| 名詞 | 意思 | 在本專案怎麼用 |
| --- | --- | --- |
| 映像檔（image） | 建立容器時使用的唯讀範本，包含程式與執行環境。 | Python 映像檔包含 Python 3.12、Psycopg 和 `app.py`。 |
| 容器（container） | 依照映像檔建立的執行環境。 | 每個服務有自己的主要程序、檔案視圖與容器網路介面。 |
| Docker Compose | 管理多個 Docker 服務的工具。它讀取 YAML 設定檔，以縮排辨識設定的層級。 | 建立三個服務、安排啟動順序、接上網路及資料 volume。 |
| Volume | Docker 管理的儲存空間，可以在容器移除後保留。 | `postgres_data` 掛載到資料庫容器的 `/var/lib/postgresql/data`。 |

Linux 容器共用執行環境的 Linux 核心。**核心**是管理程序、記憶體與硬體的部分，它為各容器提供獨立的程序和網路視圖。映像檔中的檔案是唯讀的。容器執行時另外取得自己的**可寫層**，用來存放一般的檔案變動。移除容器時，這層也會移除。掛載進容器的 volume 由 Docker 另外管理，所以資料庫可以在新容器裡繼續讀取原本的資料。[Docker 官方容器說明](https://docs.docker.com/learn/content/what-is-a-container/) · [Docker volume 說明](https://docs.docker.com/engine/storage/volumes/)

### Dockerfile 如何建置 Python 服務

| Dockerfile 指令 | 功能 |
| --- | --- |
| `FROM python:3.12-slim` | 以已安裝 Python 3.12 的精簡映像檔為基礎。 |
| `ENV PYTHONUNBUFFERED=1` | 讓 Python 立即輸出執行訊息，方便用 Docker 查看日誌。 |
| `WORKDIR /app` | 建立並切換到映像檔內的 `/app`。後續的相對路徑以此為準。 |
| `COPY requirements.txt .` | 把依賴清單複製到映像檔內的 `/app/requirements.txt`。 |
| `RUN python -m pip install --no-cache-dir -r requirements.txt` | 建置時用 Python 執行套件管理工具 pip。`-r` 指定依賴清單，`--no-cache-dir` 省去 pip 的下載快取。Psycopg 安裝在映像檔內。 |
| `COPY app.py .` | 把後端程式複製到映像檔內的 `/app/app.py`。 |
| `EXPOSE 8000` | 標記後端在容器內使用 `8000` 連接埠。實際要讓主機連入時，仍需透過 Compose 的 `ports` 設定。 |
| `CMD ["python", "app.py"]` | 啟動容器時，預設執行 `python app.py`。 |

建置時，Docker 會根據 `.dockerignore` 篩選可供 `COPY` 使用的檔案。本專案只把後端程式和依賴清單放進 Python 映像檔。先安裝依賴、再複製程式碼，通常可以在只改 `app.py` 時重用原本安裝套件的建置結果。[Dockerfile 指令參考](https://docs.docker.com/reference/dockerfile/)

### Compose 如何把服務接起來

- **連接埠對應（`ports`）**。預設把你電腦的 `127.0.0.1:8080` 接到 Nginx 容器的 `80`。瀏覽器只要連到 Nginx，就能取得前端和 API 的回應。
- **服務網路（`networks`）**。`web` 網路連接 Nginx 和 Python，Nginx 可透過服務名稱找到 `api:8000`。`data` 網路連接 Python 和 PostgreSQL，Python 用 `db:5432` 連資料庫。`data` 設為 `internal`，資料庫無需發布主機連接埠。
- **目錄掛載**。將主機的 `web/` 和 Nginx 設定接到 Nginx 容器內。設定最後的 `:ro` 表示容器可以讀取這些檔案。PostgreSQL 也透過唯讀掛載，在空白資料庫初次初始化時讀取 `init.sql`。
- **具名 volume**。`postgres_data` 由 Docker 管理，PostgreSQL 可以讀寫。重新建立資料庫容器時，Compose 會把同一個 volume 掛回去。
- **健康檢查（`healthcheck`）**。資料庫用 `pg_isready` 檢查是否接受連線。Python 的健康檢查會發送 HTTP 請求到容器內的 `/api/health`，確認 API 能查詢留言表。`depends_on` 的 `service_healthy` 條件讓服務依 `db → api → nginx` 的順序準備好。

[Docker Compose 網路說明](https://docs.docker.com/compose/how-tos/networking/) · [Compose 服務啟動順序](https://docs.docker.com/compose/how-tos/startup-order/) · [PostgreSQL 官方映像檔](https://hub.docker.com/_/postgres)

Compose 會自動執行下列健康檢查。

| 服務 | 執行的檢查 |
| --- | --- |
| `db` | `pg_isready -h 127.0.0.1 -U hw5 -d hw5` 檢查容器內的 PostgreSQL 是否接受 TCP 連線。`-h` 是主機位置，`-U` 是資料庫使用者，`-d` 是資料庫名稱。 |
| `api` | `python -c` 執行 Compose 設定中的一行 Python 程式。它用標準函式庫 `urllib.request` 呼叫容器內的 `http://127.0.0.1:8000/api/health`，等待最多 2 秒。Python 在資料庫查詢成功時回傳 HTTP `200`，健康檢查才會通過。 |

## 3. 實作一｜確認環境並建置映像檔

使用 Bash 終端機，從儲存庫根目錄執行。第一次建置與啟動需要網路來取得映像檔和 Psycopg。

```bash
cd homework/hw5
docker version
docker compose version
```

| 指令 | 功能與預期結果 |
| --- | --- |
| `cd homework/hw5` | 切換到 HW5 目錄，讓 Compose 能找到這裡的 `docker-compose.yml`。 |
| `docker version` | 顯示 Docker 指令程式（`Client`）和引擎（`Server`）的版本。兩段都有版本資訊，表示終端機可以連到負責建置映像檔、執行容器的引擎。 |
| `docker compose version` | 確認 Docker Compose 指令可用，並查看版本。 |

### 設定本次終端機的資料庫密碼

準備一組只供這份作業使用的密碼，依序執行下列指令。畫面會提示你輸入密碼，輸入時字元會隱藏。日後如果要在新終端機啟動同一個資料庫，請重新輸入第一次初始化時使用的密碼。

```bash
read -rsp '輸入 HW5 資料庫密碼：' HW5_DB_PASSWORD
printf '\n'
export HW5_DB_PASSWORD
```

| 指令 | 功能 |
| --- | --- |
| `read -rsp '輸入 HW5 資料庫密碼：' HW5_DB_PASSWORD` | 把你輸入的一行存到 `HW5_DB_PASSWORD`。`-r` 保留反斜線，`-s` 隱藏輸入，`-p` 顯示提示。 |
| `printf '\n'` | 印出換行，讓提示字元回到下一行。 |
| `export HW5_DB_PASSWORD` | 讓從這個終端機啟動的 Compose 讀到變數。Compose 會把同一值交給 PostgreSQL 初始化和 Python 連線。 |

### 檢查設定並建置

```bash
docker compose config --quiet
docker compose build api
```

| 指令 | 功能與預期結果 |
| --- | --- |
| `docker compose config --quiet` | 檢查 YAML 設定、服務關聯及變數能否正確解析。`--quiet` 在成功時省略展開後的設定內容。 |
| `docker compose build api` | 只建置 `api` 服務。Docker 依 Dockerfile 準備 Python、安裝 Psycopg 並複製後端程式。完成後會得到映像檔，容器會在下一個實作啟動。 |

## 4. 實作二｜啟動服務並查看容器

```bash
docker compose up -d --wait
docker compose ps
docker compose images
```

| 指令 | 功能與預期結果 |
| --- | --- |
| `docker compose up -d --wait` | 建立並啟動三個服務。需要時會先取得 Nginx 和 PostgreSQL 映像檔。`-d` 讓服務在背景執行，`--wait` 等各服務達到執行中或通過健康檢查。 |
| `docker compose ps` | 列出這個專案的容器、狀態和對應的連接埠。`db` 與 `api` 應為 `healthy`，`nginx` 應為 `Up`，並顯示 `127.0.0.1:8080->80/tcp`。 |
| `docker compose images` | 列出這個專案的容器使用哪些映像檔。可以看到 Nginx、PostgreSQL 和剛才建置的 Python 映像檔。 |

現在開啟 [http://127.0.0.1:8080](http://127.0.0.1:8080)。第一次啟動應顯示「目前還沒有留言」。送出一則文字，確認「最近留言」出現內容和時間。

## 5. 實作三｜驗證反向代理和資料庫

以下指令分別在系統入口、服務日誌和資料庫確認剛才的操作。

```bash
curl -i http://127.0.0.1:8080/api/health
docker compose logs --tail=30 nginx api db
docker compose exec db psql -U hw5 -d hw5 -c 'SELECT id, body, created_at FROM messages ORDER BY id DESC LIMIT 20;'
```

| 指令 | 功能與預期結果 |
| --- | --- |
| `curl -i http://127.0.0.1:8080/api/health` | 透過 Nginx 的主機連接埠發送 HTTP GET。`-i` 會一併顯示回應標頭。應看到 `200 OK` 和 `{"status": "ok"}`，表示請求經 Nginx 到 Python，且 Python 可以查詢 PostgreSQL。 |
| `docker compose logs --tail=30 nginx api db` | 查看三個服務各自最後 30 行日誌。送出留言後，可以在 Nginx 和 Python 的日誌找到 `POST /api/messages` 與 `201`。 |
| `docker compose exec db psql -U hw5 -d hw5 -c 'SELECT …;'` | `exec db` 在執行中的資料庫容器內啟動 PostgreSQL 的指令工具 `psql`。`-U hw5` 選擇資料庫使用者，`-d hw5` 選擇資料庫，`-c` 執行後面的 SQL 後離開。`SELECT` 指定要顯示的欄位，`ORDER BY id DESC` 按留言編號從大到小排列，`LIMIT 20` 限制最多 20 筆。結果應含剛才送出的文字。 |

`200` 是查詢成功，`201` 是新增成功。直接查詢 PostgreSQL 可以確認留言已經寫到資料庫。

## 6. 實作四｜重建容器後確認留言仍在

先確定網頁上至少有一則留言，再依序執行。

```bash
docker compose down
docker compose up -d --wait
docker compose ps
```

| 指令 | 功能與預期結果 |
| --- | --- |
| `docker compose down` | 停止並移除這個專案的三個容器和網路。資料庫的具名 volume 會保留。 |
| `docker compose up -d --wait` | 建立新的容器和網路，並把原有的 `postgres_data` 掛回 PostgreSQL。等待服務就緒後再回到終端機。 |
| `docker compose ps` | 查看這次重新建立的容器，確認資料庫和後端已通過健康檢查。 |

重新整理留言板。剛才的留言應該還在，因為 PostgreSQL 的資料存放在獨立於容器的 volume。[Compose 關閉服務說明](https://docs.docker.com/reference/cli/docker/compose/down/)

## 7. 修改後端、排查問題與停止服務

- **修改 Python 後端**。執行 `docker compose up -d --build --wait api`。`--build` 先依目前的程式檔重建映像檔，`api` 指定要更新的服務，`-d --wait` 讓服務在背景運行並等待就緒。Nginx 透過服務名稱重新查到 API 容器。
- **Docker 只顯示 Client 或回報連線錯誤**。先確認 Docker 引擎已啟動，以及目前帳號有權連線，再重跑第 3 節的版本檢查。
- **8080 已被使用**。例如執行 `export HW5_PORT=8081`，讓 Compose 將 Nginx 對應到電腦的 8081。再執行第 4 節的啟動指令，改用 `http://127.0.0.1:8081`。後續發出 HTTP 請求時也使用這個連接埠。
- **API 健康檢查失敗**。用第 5 節的日誌指令查看 `api` 和 `db` 的錯誤。若之前已初始化資料庫，重新輸入第一次使用的密碼再啟動。改變終端機裡的密碼變數不會更新舊資料庫的帳號。
- **作業演示結束**。執行 `docker compose down` 可移除這次的容器、保留留言。如果確定要清空練習資料，`docker compose down --volumes` 的 `--volumes` 也會移除本專案的資料庫 volume。下次啟動會從空白資料庫開始。
