/**
 * ============================================================================
 * LINE Chat Preview Helper - Service Worker (background.js)
 * ============================================================================
 * content.js から chrome.runtime.sendMessage で依頼を受け、
 * CORS制約のある外部サイトへの fetch を代行する。
 * ============================================================================
 */

// =====================================================
// 🔥 Hot Reload（開発用） — dev-server.js 起動時のみ有効
// =====================================================
// 仕組み:
//   1. dev-server.js がファイル変更を検知してバージョン番号を更新
//   2. chrome.alarms が 30 秒ごとにポーリングして変更を検知
//   3. chrome.runtime.reload() で拡張機能をリロード
//   4. サービスワーカー再起動時に _hotReloadPending フラグを確認し
//      chat.line.biz タブを自動リフレッシュ
// ※ dev-server.js が起動していない場合は fetch が失敗してサイレントに無視される

const _HR_URL = 'http://localhost:9876';
let _hrLastVersion = null;

// サービスワーカー起動時: リロード待ちフラグがあればタブを更新
chrome.storage.local.get('_hotReloadPending').then(({ _hotReloadPending }) => {
    if (!_hotReloadPending) return;
    chrome.storage.local.remove('_hotReloadPending');
    chrome.tabs.query({ url: 'https://chat.line.biz/*' }, (tabs) => {
        if (tabs.length === 0) return;
        console.log(`♻️ [HotReload] chat.line.biz を ${tabs.length} タブ更新`);
        tabs.forEach(tab => chrome.tabs.reload(tab.id));
    });
});

// 30 秒ごとにバージョンをポーリング（Chrome の alarm 最短間隔: 0.5 分 = 30 秒）
chrome.alarms.create('_hot-reload', { periodInMinutes: 0.5 });

chrome.alarms.onAlarm.addListener(async (alarm) => {
    if (alarm.name !== '_hot-reload') return;
    try {
        const res = await fetch(_HR_URL, { cache: 'no-store' });
        const v   = await res.text();
        if (_hrLastVersion !== null && v !== _hrLastVersion) {
            console.log(`🔥 [HotReload] 変更検知 (${_hrLastVersion} → ${v}) → リロード`);
            await chrome.storage.local.set({ _hotReloadPending: true });
            chrome.runtime.reload(); // 拡張機能リロード → SW 再起動 → タブ更新
        }
        _hrLastVersion = v;
    } catch {
        // dev-server.js 未起動時はここに来るだけ（本番環境に影響なし）
    }
});

// =====================================================

chrome.runtime.onMessage.addListener((msg, sender, sendResponse) => {

    // 🔥 Hot Reload: content.js からの通知を受けて拡張機能をリロード
    if (msg.type === '_HOT_RELOAD') {
        console.log('🔥 [HotReload] content.js から通知受信 → リロード');
        chrome.storage.local.set({ _hotReloadPending: true }).then(() => {
            chrome.runtime.reload();
        });
        return false;
    }

    // ポータルサイトのJSON APIにPOSTしてスケジュールを取得する
    if (msg.type === 'FETCH_PORTAL_JSON') {
        const { url, body } = msg;
        if (!url || !url.startsWith('https://')) {
            sendResponse({ ok: false, error: '不正なURL' });
            return false;
        }

        fetch(url, {
            method: 'POST',
            headers: {
                'Content-Type': 'application/x-www-form-urlencoded',
                'Accept': 'application/json, text/javascript, */*; q=0.01',
                'Accept-Language': 'ja,en;q=0.9',
                'X-Requested-With': 'XMLHttpRequest',
            },
            body: body,
        })
            .then(r => {
                if (!r.ok) throw new Error(`HTTP ${r.status}`);
                return r.json();
            })
            .then(data => sendResponse({ ok: true, data }))
            .catch(err => sendResponse({ ok: false, error: err.message }));

        return true; // 非同期レスポンスを保持するために必須
    }

    // ポータルサイトの店舗ページHTMLをGETで取得する（設定抽出用）
    if (msg.type === 'FETCH_PORTAL_PAGE') {
        const { url } = msg;
        if (!url || !url.startsWith('https://')) {
            sendResponse({ ok: false, error: '不正なURL' });
            return false;
        }

        fetch(url, {
            method: 'GET',
            headers: {
                'Accept': 'text/html,application/xhtml+xml',
                'Accept-Language': 'ja,en;q=0.9',
            },
        })
            .then(r => {
                if (!r.ok) throw new Error(`HTTP ${r.status}`);
                return r.text();
            })
            .then(html => sendResponse({ ok: true, html }))
            .catch(err => sendResponse({ ok: false, error: err.message }));

        return true;
    }

    // Anthropic API (Claude) へのリクエスト代行（代済み入力のAI解析用）
    if (msg.type === 'FETCH_ANTHROPIC_API') {
        const { apiKey, body } = msg;
        if (!apiKey) {
            sendResponse({ ok: false, error: 'APIキーが未設定です' });
            return false;
        }

        fetch('https://api.anthropic.com/v1/messages', {
            method: 'POST',
            headers: {
                'Content-Type': 'application/json',
                'x-api-key': apiKey,
                'anthropic-version': '2023-06-01',
                'anthropic-dangerous-direct-browser-access': 'true',
            },
            body: JSON.stringify(body),
        })
            .then(r => {
                if (!r.ok) return r.json().then(err => { throw new Error(err?.error?.message || `HTTP ${r.status}`); });
                return r.json();
            })
            .then(data => sendResponse({ ok: true, data }))
            .catch(err => sendResponse({ ok: false, error: err.message }));

        return true;
    }

});
