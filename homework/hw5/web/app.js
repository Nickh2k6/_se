const form = document.querySelector("#message-form");
const input = document.querySelector("#message");
const submit = form.querySelector("button");
const submitStatus = document.querySelector("#submit-status");
const loadStatus = document.querySelector("#load-status");
const list = document.querySelector("#message-list");
const refresh = document.querySelector("#refresh");
let latestLoad = 0;

async function loadMessages() {
    const load = ++latestLoad;
    refresh.disabled = true;
    loadStatus.textContent = "載入中…";

    try {
        const response = await fetch("/api/messages", { cache: "no-store" });
        if (!response.ok) throw new Error(`HTTP ${response.status}`);
        const { messages } = await response.json();
        if (load !== latestLoad) return;

        list.replaceChildren(...messages.map((message) => {
            const item = document.createElement("li");
            const timestamp = document.createElement("time");
            const body = document.createElement("p");
            timestamp.dateTime = message.created_at;
            timestamp.textContent = new Date(message.created_at).toLocaleString("zh-TW");
            body.textContent = message.body;
            item.append(timestamp, body);
            return item;
        }));
        loadStatus.textContent = messages.length ? "" : "目前還沒有留言。";
    } catch {
        if (load === latestLoad) loadStatus.textContent = "讀取失敗，請重新整理。";
    } finally {
        if (load === latestLoad) refresh.disabled = false;
    }
}

form.addEventListener("submit", async (event) => {
    event.preventDefault();
    const body = input.value.trim();
    if (!body || [...body].length > 280) {
        submitStatus.textContent = "請輸入 1 到 280 個字的留言。";
        input.focus();
        return;
    }

    submit.disabled = true;
    submitStatus.textContent = "送出中…";

    try {
        const response = await fetch("/api/messages", {
            method: "POST",
            headers: { "Content-Type": "application/json" },
            body: JSON.stringify({ body }),
        });
        if (!response.ok) throw new Error(`HTTP ${response.status}`);
    } catch {
        submitStatus.textContent = "送出失敗，請確認服務運作後再試。";
        return;
    } finally {
        submit.disabled = false;
    }

    form.reset();
    submitStatus.textContent = "留言已儲存。";
    await loadMessages();
});

refresh.addEventListener("click", loadMessages);
loadMessages();
