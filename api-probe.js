// ==========================================
// LINE API 同期ブリッジ (MAIN world)
// ==========================================
// manifest.json: "world": "MAIN", "run_at": "document_start"
// LINEのJSと同じページコンテキストで動作し、XHR通信を傍受・代行する。
// content.js とは CustomEvent で双方向通信。
(() => {
    if (window.__lineApiSyncBridge) return;
    window.__lineApiSyncBridge = true;

    let botId = null;

    // content.js へイベント送信
    const emit = (detail) => {
        document.dispatchEvent(new CustomEvent('line-api-sync', { detail }));
    };

    // --- XHR インターセプト（パッシブ傍受）---
    const _origOpen = XMLHttpRequest.prototype.open;
    const _origSend = XMLHttpRequest.prototype.send;

    XMLHttpRequest.prototype.open = function(method, url, ...rest) {
        this._syncMeta = { method, url };
        return _origOpen.call(this, method, url, ...rest);
    };

    XMLHttpRequest.prototype.send = function(body) {
        const meta = this._syncMeta || {};
        const url = meta.url || '';

        // 自前リクエスト（active fetch）はパッシブ傍受しない
        if (!meta._ownRequest && url) {
            // botId 自動検出
            if (!botId) {
                const m = url.match(/\/bots\/(U[a-f0-9]{32})\//);
                if (m) {
                    botId = m[1];
                    emit({ type: 'botId', botId });
                    console.log('🔄 [APIブリッジ] botId検出:', botId);
                }
            }

            // パッシブ: メッセージAPI傍受
            if (/\/api\/v3\/bots\/[^/]+\/chats\/[^/]+\/messages/.test(url)) {
                this.addEventListener('load', function() {
                    if (this.status !== 200 || this._syncMeta?._ownRequest) return;
                    try {
                        const cid = url.match(/\/chats\/(U[a-f0-9]+)\//)?.[1];
                        if (cid) emit({ type: 'passiveMessages', chatId: cid, data: JSON.parse(this.responseText) });
                    } catch (_) {}
                });
            }

            // パッシブ: チャット一覧傍受
            if (/\/api\/v2\/bots\/[^/]+\/chats\?/.test(url)) {
                this.addEventListener('load', function() {
                    if (this.status !== 200 || this._syncMeta?._ownRequest) return;
                    try {
                        emit({ type: 'passiveChatList', data: JSON.parse(this.responseText) });
                    } catch (_) {}
                });
            }
        }

        return _origSend.call(this, body);
    };

    // --- fetch() インターセプト（パッシブ傍受）---
    const _origFetch = window.fetch;
    window.fetch = function(input, init) {
        const url = typeof input === 'string' ? input : input?.url || '';
        if (url && /\/api\/v\d+\/bots\/[^/]+\/chats(\?|$)/.test(url)) {
            // botId検出
            if (!botId) {
                const m = url.match(/\/bots\/(U[a-f0-9]{32})\//);
                if (m) { botId = m[1]; emit({ type: 'botId', botId }); }
            }
            return _origFetch.apply(this, arguments).then(res => {
                const clone = res.clone();
                clone.json().then(d => {
                    emit({ type: 'passiveChatList', data: d });
                }).catch(() => {});
                return res;
            });
        }
        return _origFetch.apply(this, arguments);
    };

    // --- content.js からのコマンド受信（能動的API呼び出し）---
    document.addEventListener('line-api-cmd', (e) => {
        const { action, reqId, chatId, params } = e.detail || {};
        if (!botId) {
            emit({ type: 'res', reqId, error: 'botId未検出。チャットを1つ開いてください。' });
            return;
        }

        let url;
        if (action === 'chatList') {
            const limit = params?.limit || 25;
            // LINE APIページネーション: パラメータ名は &next= （&cursor=ではない）
            // SPAと同じ全パラメータを常に保持
            if (params?.cursor) {
                url = `/api/v2/bots/${botId}/chats?folderType=ALL&tagIds=&autoTagIds=&limit=${limit}&next=${params.cursor}&prioritizePinnedChat=true`;
            } else {
                url = `/api/v2/bots/${botId}/chats?folderType=ALL&tagIds=&autoTagIds=&limit=${limit}&prioritizePinnedChat=true`;
            }
        } else if (action === 'messages' && chatId) {
            url = `/api/v3/bots/${botId}/chats/${chatId}/messages`;
        } else if (action === 'chatInfo' && chatId) {
            url = `/api/v1/bots/${botId}/chats/${chatId}`;
        } else if (action === 'getBotId') {
            emit({ type: 'res', reqId, botId });
            return;
        } else {
            emit({ type: 'res', reqId, error: `Unknown action: ${action}` });
            return;
        }

        const xhr = new XMLHttpRequest();
        xhr.open('GET', url);
        // open後に自前リクエストフラグを付与（openでsyncMetaが上書きされるため）
        xhr._syncMeta._ownRequest = true;
        xhr.setRequestHeader('Cache-Control', 'no-cache');
        xhr.setRequestHeader('Pragma', 'no-cache');

        xhr.onload = () => {
            try {
                emit({ type: 'res', reqId, action, chatId, data: JSON.parse(xhr.responseText) });
            } catch (err) {
                emit({ type: 'res', reqId, error: `JSON parse failed: ${err.message}` });
            }
        };
        xhr.onerror = () => {
            emit({ type: 'res', reqId, error: 'Network error' });
        };
        xhr.send();
    });

    console.log('🔄 [APIブリッジ] MAIN world 起動完了');
})();
