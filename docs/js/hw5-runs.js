// hw5 Docker Compose 留言板在本機執行中時實際跑出的輸出（2026-12-11，只有讀取，沒有寫入）
export const RUNS = [
 {
  "id": "ps",
  "label": "三個容器",
  "cmd": "docker ps --filter name=hw5- --format 'table {{.Names}}\\t{{.Image}}\\t{{.Status}}\\t{{.Ports}}'",
  "lines": [
   "NAMES         IMAGE                  STATUS                 PORTS",
   "hw5-nginx-1   nginx:1.28-alpine      Up 2 hours             127.0.0.1:8080->80/tcp",
   "hw5-api-1     hw5-api                Up 2 hours (healthy)   8000/tcp",
   "hw5-db-1      postgres:17-bookworm   Up 2 hours (healthy)   5432/tcp"
  ],
  "exit": 0,
  "note": "三個容器都在跑，db 和 api 通過健康檢查；只有 nginx 把 8080 開給這台電腦。"
 },
 {
  "id": "health",
  "label": "健康檢查",
  "cmd": "curl -si http://127.0.0.1:8080/api/health",
  "lines": [
   "HTTP/1.1 200 OK",
   "Server: nginx/1.28.3",
   "Date: Thu, 10 Dec 2026 17:25:02 GMT",
   "Content-Type: application/json; charset=utf-8",
   "Content-Length: 16",
   "Connection: keep-alive",
   "",
   "{\"status\": \"ok\"}"
  ],
  "exit": 0,
  "note": "從 8080 進來，經過 Nginx、Python，再查一次資料庫，三層都通才回 200。"
 },
 {
  "id": "messages",
  "label": "讀留言",
  "cmd": "curl -s http://127.0.0.1:8080/api/messages",
  "lines": [
   "{\"messages\": [{\"id\": 1, \"body\": \"111111\", \"created_at\": \"2026-12-10T15:06:46.123448+00:00\"}]}"
  ],
  "exit": 0,
  "note": "透過 Nginx 拿留言列表。資料庫裡目前只有一則測試留言。"
 },
 {
  "id": "networks",
  "label": "兩個網路",
  "cmd": "docker network ls --filter name=hw5_",
  "lines": [
   "NETWORK ID     NAME       DRIVER    SCOPE",
   "7deef8d55267   hw5_data   bridge    local",
   "7177d976a3a6   hw5_web    bridge    local"
  ],
  "exit": 0,
  "note": "web 網路接 Nginx 和 Python，data 網路接 Python 和資料庫。"
 },
 {
  "id": "internal",
  "label": "內部網路",
  "cmd": "docker network inspect hw5_data --format 'internal={{.Internal}}'",
  "lines": [
   "internal=true"
  ],
  "exit": 0,
  "note": "data 網路設成 internal，資料庫不對外開放。"
 },
 {
  "id": "volume",
  "label": "資料保存",
  "cmd": "docker volume ls --filter name=hw5_",
  "lines": [
   "DRIVER    VOLUME NAME",
   "local     hw5_postgres_data"
  ],
  "exit": 0,
  "note": "留言存在這個 volume，容器刪掉重建也還在。"
 }
];
