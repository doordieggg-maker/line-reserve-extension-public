/**
 * ============================================================================
 * LINE公式アカウント チャット拡張機能 - メインスクリプト
 * ============================================================================
 * 【主な機能】
 * 1. 定型文ボタンの表示と、テキストエリアへのワンクリック挿入
 * 2. Gemini APIを利用したAI文脈解析（サジェスト機能・自動予約抽出）
 * 3. キャスト一覧・予約状況の管理（chrome.storageを利用した永続化）
 * 4. 受信メッセージプレビューの自動開閉（マウスオーバー連動）
 * 5. 話題のキャストの直近予約を自動ポップアップ表示
 * 6. 予約ステータス（接客中・45分前確認など）の可視化
 * 7. 空き時間（待機時間）の自動可視化と手動追加機能
 * 8. 予約一覧から対象顧客のチャットへの自動遷移機能
 * 9. ワンクリック定型文の「最短時間」自動入力機能
 * ============================================================================
 */

// ==========================================
// 【共通変数】 グローバルステート管理
// ==========================================
let closeTimeout = null;
let hoverTimer = null;
let currentProcessId = 0;
let activeChatRow = null;
let pendingChatRow = null;
let lastMouseX = 0;
let lastMouseY = 0;

let isScraping = false;
let lastRenderedTemplates = null;
let lastRenderedOrder = null;

let prefetchStatus = 'idle';
let prefetchedIntent = 'OTHER';
let prefetchedLines = [];
let currentTargetCast = null;
let currentTargetDate = 'ANY';
let lastChatHistoryHash = "";
let prefetchTimer = null;
let chatHistoryCheckTimer = null;
let lastActiveCustomerId = "";

let lastResolvedStatusMap = {};
let currentSuggestedTime = null;
let aiAnalysisCache = {}; // 顧客ごとのAI解析結果を保持するキャッシュ
const AI_CACHE_MAX = 30;  // メモリリーク防止: 最大エントリ数
let selectedGapSlotIndex = -1; // スタッフが手動選択した空き枠のインデックス（-1 = 自動）
let autoInsertedHashes = {}; // 自動入力済み { customerId: hash } 案B: ハッシュが変わったら再入力を許可
let pendingHashUpdate = {};  // 送信後の次ハッシュ変更で自動入力を抑制するフラグ { customerId: true }
let autoInsertActive = {};   // テキスト挿入済み未送信フラグ { customerId: true }
let autoInsertListeners = {}; // textarea inputリスナー参照（チャット切替時に除去するため）

// 予約データ同期機能 グローバルステート
let syncRunning = false;  // 同期実行中フラグ（個別トーストを抑制）
let syncAbortFlag = false; // 同期キャンセルフラグ

// チャット文字倍率
let _chatZoomLevel = 100;

// アカウント背景色テーマ
let _lastAccountId = '';

// ==========================================
// 【インスタンス管理】複数content.jsインスタンス対策
// ==========================================
// 拡張機能リロードや SPA ナビゲーションで古いインスタンスが残ることを防ぐ。
// DOM CustomEvent は同一タブの全 content.js インスタンスで共有されるため、
// 新しいインスタンスが起動したら旧インスタンスを無効化できる。
const _LINE_EXT_EVENT = 'line-ext-instance-started';
const _MY_INSTANCE_ID = `${Date.now()}_${Math.random().toString(36).slice(2)}`;
let _instanceActive = true;

const _INST = _MY_INSTANCE_ID.slice(-6); // ログ表示用の短縮ID
console.log(`🆕 [INST:${_INST}] content.js 起動`);

document.addEventListener(_LINE_EXT_EVENT, (e) => {
    if (e.detail && e.detail.id !== _MY_INSTANCE_ID) {
        _instanceActive = false;
        console.log(`🛑 [INST:${_INST}] 旧インスタンス停止 (新インスタンス検出: ${String(e.detail.id).slice(-6)})`);
    }
});
// 自分が起動したことを他インスタンスへ通知（旧インスタンスを停止させる）
document.dispatchEvent(new CustomEvent(_LINE_EXT_EVENT, { detail: { id: _MY_INSTANCE_ID } }));

// ==========================================
// 【0】ストレージ管理 (chrome.storage.local) + Write-through メモリキャッシュ
// ==========================================
const _storageCache = {};
const _storageCacheReady = {}; // 各キーの初回ロード済みフラグ

const storageGet = async (key, defaultVal = null) => {
    if (!chrome?.runtime?.id) return defaultVal;
    if (_storageCacheReady[key]) {
        return _storageCache[key] !== undefined ? _storageCache[key] : defaultVal;
    }
    try {
        const result = await chrome.storage.local.get(key);
        const val = result[key] !== undefined ? result[key] : defaultVal;
        _storageCache[key] = val;
        _storageCacheReady[key] = true;
        return val;
    } catch (e) { return defaultVal; }
};

const storageSet = async (key, val) => {
    if (!chrome?.runtime?.id) return;
    _storageCache[key] = val;
    _storageCacheReady[key] = true;
    try { await chrome.storage.local.set({ [key]: val }); } catch (e) { }
};

// 他タブでの変更をキャッシュに反映
if (chrome?.storage?.onChanged) {
    chrome.storage.onChanged.addListener((changes, area) => {
        if (area !== 'local') return;
        for (const [key, { newValue }] of Object.entries(changes)) {
            _storageCache[key] = newValue;
            _storageCacheReady[key] = true;
        }
    });
}

const migrateStorage = async () => {
    const migrated = await storageGet('MIGRATED_TO_CHROME_STORAGE', false);
    if (!migrated) {
        const keysToMigrate = ['LINE_CASTS', 'LINE_RESERVATIONS', 'LINE_CUSTOM_TEMPLATES', 'LINE_TEMPLATE_ORDER', 'GEMINI_API_KEY', 'GEMINI_MODEL'];
        for (const key of keysToMigrate) {
            const val = localStorage.getItem(key);
            if (val) {
                try { await storageSet(key, JSON.parse(val)); } catch { await storageSet(key, val); }
            }
        }
        await storageSet('MIGRATED_TO_CHROME_STORAGE', true);
        console.log("✅ データを localStorage から chrome.storage.local に移行しました");
    }
};

/**
 * キャスト一覧のナンバー表記を正規化する（0埋めや不要な文字の除去）
 */
const normalizeCastData = async () => {
    let casts = await storageGet('LINE_CASTS', []);
    let cleanedCasts = [];
    let isModified = false;

    for (let c of casts) {
        if (!c.no) continue;

        let numMatch = String(c.no).match(/\d+/);
        if (!numMatch) continue;

        let normalizedNo = parseInt(numMatch[0], 10).toString();
        if (normalizedNo === 'NaN') continue;

        if (c.no !== normalizedNo) {
            isModified = true;
            c.no = normalizedNo;
        }

        let existing = cleanedCasts.find(ec => ec.no === normalizedNo && ec.lastName === c.lastName);
        if (existing) {
            isModified = true;
            if (!existing.firstName && c.firstName) existing.firstName = c.firstName;
        } else {
            cleanedCasts.push(c);
        }
    }

    if (isModified) {
        await storageSet('LINE_CASTS', cleanedCasts);
    }
};

// ==========================================
// 【0.5】ユーティリティ関数（共通処理）
// ==========================================

/** 現在のLINE公式アカウントIDをURLパスから取得 */
const getAccountId = () => (window.location.pathname.split('/')[1] || '');

/** 現在のLINE公式アカウント表示名をDOMから取得 */
const getAccountDisplayName = () => {
    const el = document.querySelector('.account-name');
    if (el) { const t = el.textContent.trim(); if (t) return t; }
    return getAccountId().slice(0, 8) || '不明';
};

/** Shadow DOM経由でLINEのテキストエリアを取得する */
const getLineTextarea = () => {
    const host = document.querySelector('textarea-ex#editor');
    return (host && host.shadowRoot)
        ? host.shadowRoot.querySelector('textarea')
        : document.querySelector('textarea.input');
};

/** チャットメッセージエリアを一番下にスムーズスクロールする */
const scrollChatToBottom = (behavior = 'smooth') => {
    const chatEl = document.querySelector('.chat-item-text');
    if (!chatEl) return;
    let el = chatEl.parentElement;
    while (el && el !== document.body) {
        if (el.classList.contains('list-group')) break;
        const s = getComputedStyle(el);
        if (s.overflowY === 'auto' || s.overflowY === 'scroll') {
            el.scrollTo({ top: el.scrollHeight, behavior });
            break;
        }
        el = el.parentElement;
    }
};

/** テキストエリアの高さ変更を監視し、チャットを一番下にスクロール */
let _textareaResizeObserverSet = false;
const setupTextareaResizeObserver = () => {
    if (_textareaResizeObserverSet) return;
    const host = document.querySelector('textarea-ex#editor');
    if (!host) return;
    _textareaResizeObserverSet = true;
    let lastHeight = host.offsetHeight;
    new ResizeObserver(() => {
        const newHeight = host.offsetHeight;
        if (newHeight !== lastHeight) {
            lastHeight = newHeight;
            scrollChatToBottom('smooth');
        }
    }).observe(host);
};

/**
 * 文字列の簡易ハッシュ値を生成する（キャッシュキー用）
 * チャット内容が同一かどうかを高速に判定するために使用
 */
const simpleHash = (str) => {
    let hash = 0;
    for (let i = 0; i < str.length; i++) {
        const char = str.charCodeAt(i);
        hash = ((hash << 5) - hash) + char;
        hash |= 0;
    }
    return hash.toString(36);
};

const parseDateFromContext = (messageYear, messageMonth, resMonth, resDay, hours, minutes) => {
    let year = messageYear;
    if (messageMonth >= 11 && resMonth <= 2) {
        year += 1;
    }
    return new Date(year, resMonth - 1, resDay, hours, minutes).getTime();
};

// エポックmsを "HH:MM" 形式（<input type="time"> 用）に変換する
const toTimeInputValue = (ms) => {
    if (!ms) return '';
    const d = new Date(ms);
    return `${String(d.getHours()).padStart(2,'0')}:${String(d.getMinutes()).padStart(2,'0')}`;
};

/**
 * キャスト名からNoと名前を抽出・正規化する
 * @param {string} rawName
 * @returns {object} { noStr: string|null, name: string, cleanName: string }
 */
const parseCastName = (rawName) => {
    let cleanName = rawName.replace(/本指名/g, '').replace(/初指名/g, '').replace(/さん/g, '').trim();
    let noStr = null;
    let name = cleanName;

    const match = cleanName.match(/^(?:No\.?)?0*(\d+)[\s　]*(.+)$/i);
    if (match) {
        noStr = parseInt(match[1], 10).toString();
        name = match[2].trim();
        cleanName = `No.${noStr} ${name}`;
    }
    return { noStr, name, cleanName };
};

const formatTime = (ms) => {
    const d = new Date(ms);
    return `${d.getHours()}:${String(d.getMinutes()).padStart(2,'0')}`;
};

const formatTimeRange = (startMs, endMs) => {
    return `${formatTime(startMs)}-${formatTime(endMs)}`;
};

/**
 * 予約のステータス情報（CSSクラス、表示用HTMLなど）を判定して返す
 */
const getReservationStatusInfo = (r, nowTime) => {
    const sTime = r.startTime;
    const eTime = r.endTime;

    let cardClass = '';
    let statusHtml = '';
    let statusEmoji = '';
    let isClickable = false;

    if (eTime < nowTime) {
        cardClass = 'is-past';
        statusEmoji = '🏁';
        statusHtml = `<span class="status-badge badge-past">🏁 終了</span>`;
    } else if (sTime <= nowTime && eTime >= nowTime) {
        cardClass = 'is-active';
        statusEmoji = '💆‍♀️';
        statusHtml = `<span class="status-badge badge-active">💆‍♀️ 接客中</span>`;
    } else {
        isClickable = true;
        if (r.isConfirmed) {
            statusEmoji = '✅';
            statusHtml = `<span class="status-badge badge-confirmed modal-status-toggle" data-id="${r.id}" data-confirmed="true" style="cursor:pointer;" title="クリックで未確認に戻す">✅ 確認済</span>`;
        } else {
            if (sTime - nowTime <= 45 * 60 * 1000) {
                cardClass = 'is-warning';
                statusEmoji = '⚠️';
                statusHtml = `<span class="status-badge badge-warning modal-status-toggle" data-id="${r.id}" data-confirmed="false" style="cursor:pointer;" title="クリックで確認済にする">⚠️ 45分前</span>`;
            } else {
                statusEmoji = '⏳';
                statusHtml = `<span class="status-badge badge-waiting modal-status-toggle" data-id="${r.id}" data-confirmed="false" style="cursor:pointer;" title="クリックで確認済にする">⏳ 待機中</span>`;
            }
        }
    }
    return { cardClass, statusHtml, statusEmoji, isClickable };
};

/**
 * 予約リストから30分以上の空き枠（ギャップ）をすべて算出する
 * @param {Array} sortedReservations - 開始時刻順にソート済みの予約配列
 * @param {number} nowTime - 現在時刻（ms）
 * @param {number} minCourseMins - 最小コース時間（デフォルト30分）
 * @returns {Array} [{ startMs, endMs, durationMins, isAfterLast }]
 */
const findAvailableGaps = (sortedReservations, nowTime, minCourseMins = 30) => {
    const gaps = [];
    if (sortedReservations.length === 0) return gaps;

    // 予約間のギャップを検出
    for (let i = 0; i < sortedReservations.length - 1; i++) {
        const gapStart = sortedReservations[i].endTime;
        const gapEnd = sortedReservations[i + 1].startTime;
        if (gapEnd <= gapStart) continue; // 重複や隣接

        // 現在時刻を考慮した有効な開始時刻
        const effectiveStart = Math.max(gapStart, nowTime);
        const remainingMins = Math.floor((gapEnd - effectiveStart) / 60000);

        if (remainingMins >= minCourseMins) {
            const totalMins = Math.floor((gapEnd - gapStart) / 60000);
            gaps.push({
                startMs: gapStart,
                endMs: gapEnd,
                effectiveStartMs: effectiveStart,
                durationMins: totalMins,
                isAfterLast: false
            });
        }
    }

    // 最後の予約の後ろも空き枠として追加
    const lastRes = sortedReservations[sortedReservations.length - 1];
    const afterLastStart = Math.max(lastRes.endTime, nowTime);
    gaps.push({
        startMs: lastRes.endTime,
        endMs: Infinity,
        effectiveStartMs: afterLastStart,
        durationMins: Infinity,
        isAfterLast: true
    });

    return gaps;
};

/**
 * 最早の案内可能な空き枠を自動選択する（インデックスを返す）
 * @param {Array} gaps - findAvailableGaps の結果
 * @returns {number} 最適な空き枠のインデックス（0始まり）
 */
const findEarliestGapIndex = (gaps) => {
    if (gaps.length === 0) return -1;
    // isAfterLast でない最初のギャップがあればそれを優先
    const betweenIdx = gaps.findIndex(g => !g.isAfterLast);
    return betweenIdx >= 0 ? betweenIdx : 0;
};

/**
 * 空き時間インジケーターのHTMLを生成する
 */
const generateGapIndicatorHTML = (prevEndTime, currentStartTime) => {
    if (prevEndTime === null || currentStartTime <= prevEndTime) return '';
    const diffMins = Math.floor((currentStartTime - prevEndTime) / 60000);
    if (diffMins <= 0 || diffMins > 720) return ''; // 12時間以上は非表示

    const h = Math.floor(diffMins / 60);
    const m = diffMins % 60;
    let gapText = h > 0 ? (m > 0 ? `${h}時間${m}分` : `${h}時間`) : `${m}分`;
    return `
        <div class="res-gap-indicator">
            <div class="res-gap-line"></div>
            <span class="res-gap-text">🕒 ${gapText}の空き</span>
            <div class="res-gap-line"></div>
        </div>
    `;
};

/**
 * インターバル（調整時間）追加バッジのHTMLを生成する
 */
const generateIntervalBadgeHTML = (intervalMins) => {
    if (!intervalMins || intervalMins <= 0) return '';
    return `
        <div class="res-gap-indicator" style="margin-top: 8px; margin-bottom: 4px;">
            <div class="res-gap-line"></div>
            <span class="res-gap-text">☕ ${intervalMins}分の調整</span>
            <div class="res-gap-line"></div>
        </div>
    `;
};

/**
 * インターバル操作ボタン群のHTMLを生成する
 */
const generateIntervalControlsHTML = (castName, freeTimeStr, isMiniPanel = false, theme = null) => {
    let containerStyle = isMiniPanel
        ? `margin-top: 8px; padding: 8px; border-top: 2px solid ${theme.hlBorder}; font-weight: bold; color: ${theme.hlText}; text-align: center; background: ${theme.hlBg}; border-radius: 4px;`
        : `margin-top: 8px; padding: 6px; border-top: 1px dashed #d1d5db; background: #e0f2fe; border-radius: 4px; text-align: center;`;

    let timeLabelStyle = isMiniPanel
        ? `margin-bottom: 6px;`
        : `font-size: 11px; font-weight: 700; color: #0369a1; margin-bottom: 4px;`;

    let timeValueStyle = isMiniPanel
        ? `font-size: 16px; color: ${theme.hlTime}; margin-left: 4px;`
        : `font-size: 14px;`;

    return `
        <div style="${containerStyle}">
            <div style="${timeLabelStyle}">✨ 次の案内可能目安: <span style="${timeValueStyle}">${freeTimeStr} 〜</span></div>
            <div style="display: flex; justify-content: center; gap: 4px;">
                <button type="button" class="interval-btn add" data-cast="${castName}">+5分</button>
                <button type="button" class="interval-btn sub" data-cast="${castName}">-5分</button>
                <button type="button" class="interval-btn reset" data-cast="${castName}">ﾘｾｯﾄ</button>
            </div>
        </div>
    `;
};

/**
 * ※マーク顧客アラート: チャット一覧の※付きユーザー行を赤枠で強調
 */
const highlightCautionUsers = () => {
    const rows = document.querySelectorAll('.list-group-item-chat, .list-group-item-action');
    rows.forEach(row => {
        // 行内のユーザー名テキストを取得（h5/h6/font-weight-bold のいずれか）
        const nameEl = row.querySelector('h5, h6, .font-weight-bold');
        if (!nameEl) { row.classList.remove('chat-row-caution'); return; }
        const nameText = nameEl.textContent.trim();
        if (nameText.includes('※')) {
            row.classList.add('chat-row-caution');
        } else {
            row.classList.remove('chat-row-caution');
        }
    });
};

/**
 * ※マーク顧客アラート: 現在のチャット対象が※付きかどうかを判定
 * @returns {boolean}
 */
const isCautionCustomer = () => {
    const nEl = document.querySelector('h3.h4 .text-break-all');
    if (!nEl) return false;
    return nEl.textContent.trim().includes('※');
};

// ==========================================
// 【1】デザイン設定 (CSSをページに注入)
// ==========================================
const injectStyles = () => {
    if (document.getElementById('my-custom-styles')) return;

    const style = document.createElement('style');
    style.id = 'my-custom-styles';
    style.innerHTML = `
        /* チャット行「...」ボタンエリアを非表示
           :not(a) により <a> ナビゲーション要素は絶対に対象外にする
           直接の子セレクタ (>) でアイコン直接親のみを対象にする */
        .list-group-item-chat :not(a):has(> .la-ellipsis-vertical) {
            display: none !important;
        }
        .list-group-item-chat .la-ellipsis-vertical {
            display: none !important;
        }

        /* 左パネル チャットリスト コンパクト化 */
        .list-group-item-chat,
        .list-group-item-chat > a {
            padding: 4px 0 4px 4px !important;
            position: relative !important;
            overflow: hidden !important;
        }
        .list-group-item-chat .rounded-circle {
            width: 36px !important; height: 36px !important; min-width: 36px !important;
        }
        .list-group-item-chat h6,
        .list-group-item-chat h5,
        .list-group-item-chat .font-weight-bold {
            margin-bottom: 0 !important; line-height: 1.25 !important; font-size: 13px !important;
        }
        .list-group-item-chat .mb-1 { margin-bottom: 1px !important; }
        .list-group-item-chat .mb-2 { margin-bottom: 1px !important; }
        /* コンテンツカラムの右余白を詰める */
        .list-group-item-chat > .flex-1 {
            padding-right: 0 !important;
            margin-right: 0 !important;
        }
        /* 時刻カラムを背景透過でオーバーレイ → プレビュー文字が下まで広がる */
        .list-group-item-chat .flex-shrink-0.flex-grow-0:has(> .datetime) {
            position: absolute !important;
            top: 12px !important;
            right: 2px !important;
            margin: 0 !important;
            background: transparent !important;
            z-index: 1 !important;
            padding: 0 !important;
        }

        /* ※マーク顧客アラート: チャット行の視覚強調 */
        .chat-row-caution {
            border: 2px solid #dc2626 !important;
            background: rgba(220,38,38,0.08) !important;
            border-radius: 4px;
        }
        .chat-row-caution.active {
            border-color: #dc2626 !important;
            background: rgba(220,38,38,0.12) !important;
        }

        /* 早めご案内ボタン */
        .btn-early-guidance {
            display: inline-flex; align-items: center; gap: 4px;
            background: linear-gradient(135deg, #10b981, #059669); color: #fff;
            font-size: 13px; font-weight: 700; border: none; border-radius: 6px;
            padding: 6px 14px; cursor: pointer; margin-top: 8px;
            box-shadow: 0 2px 6px rgba(16,185,129,0.35);
            transition: transform 0.15s, box-shadow 0.15s;
            width: 100%;
            justify-content: center;
        }
        .btn-early-guidance:hover { transform: translateY(-1px); box-shadow: 0 4px 10px rgba(16,185,129,0.45); }
        .btn-early-guidance:active { transform: translateY(0); }
        @keyframes earlyGuidancePulse {
            0%, 100% { box-shadow: 0 2px 6px rgba(16,185,129,0.35); }
            50% { box-shadow: 0 0 16px rgba(16,185,129,0.7), 0 0 30px rgba(16,185,129,0.3); }
        }
        .btn-early-guidance .early-badge {
            background: rgba(255,255,255,0.25); border-radius: 4px;
            padding: 1px 6px; font-size: 11px;
        }

        /* 代済み入力モーダル */
        .walkin-overlay { position:fixed; inset:0; background:rgba(0,0,0,0.5); z-index:100000; display:flex; align-items:center; justify-content:center; }
        .walkin-modal { background:#fff; border-radius:12px; width:420px; max-height:85vh; overflow-y:auto; box-shadow:0 20px 60px rgba(0,0,0,0.3); }
        .walkin-header { display:flex; justify-content:space-between; align-items:center; padding:14px 18px; background:linear-gradient(135deg,#7c3aed,#6d28d9); color:#fff; border-radius:12px 12px 0 0; }
        .walkin-header h3 { margin:0; font-size:16px; font-weight:700; }
        .walkin-close { background:none; border:none; color:#fff; font-size:22px; cursor:pointer; padding:0 4px; opacity:0.8; }
        .walkin-close:hover { opacity:1; }
        .walkin-tabs { display:flex; border-bottom:2px solid #e5e7eb; }
        .walkin-tab { flex:1; padding:10px; text-align:center; font-size:13px; font-weight:600; cursor:pointer; border:none; background:none; color:#6b7280; transition:all 0.2s; }
        .walkin-tab.active { color:#7c3aed; border-bottom:2px solid #7c3aed; margin-bottom:-2px; }
        .walkin-tab:hover:not(.active) { background:#f9fafb; }
        .walkin-body { padding:16px 18px; }
        .walkin-field { margin-bottom:12px; }
        .walkin-field label { display:block; font-size:12px; font-weight:600; color:#374151; margin-bottom:4px; }
        .walkin-field input, .walkin-field select, .walkin-field textarea {
            width:100%; padding:8px 10px; border:1px solid #d1d5db; border-radius:6px; font-size:13px; box-sizing:border-box;
        }
        .walkin-field input:focus, .walkin-field select:focus, .walkin-field textarea:focus { outline:none; border-color:#7c3aed; box-shadow:0 0 0 2px rgba(124,58,237,0.15); }
        .walkin-nom-btns { display:flex; gap:6px; }
        .walkin-nom-btn { flex:1; padding:8px; border:2px solid #d1d5db; border-radius:6px; background:#fff; cursor:pointer; font-size:12px; font-weight:700; text-align:center; transition:all 0.15s; }
        .walkin-nom-btn:hover { border-color:#7c3aed; background:#f5f3ff; }
        .walkin-nom-btn.selected-N { border-color:#059669; background:#ecfdf5; color:#059669; }
        .walkin-nom-btn.selected-P { border-color:#db2777; background:#fdf2f8; color:#db2777; }
        .walkin-nom-btn.selected-F { border-color:#2563eb; background:#eff6ff; color:#2563eb; }
        .walkin-submit { width:100%; padding:12px; border:none; border-radius:8px; background:linear-gradient(135deg,#7c3aed,#6d28d9); color:#fff; font-size:14px; font-weight:700; cursor:pointer; margin-top:8px; transition:transform 0.15s; }
        .walkin-submit:hover { transform:translateY(-1px); }
        .walkin-submit:disabled { opacity:0.5; cursor:not-allowed; transform:none; }
        .walkin-ai-area { margin-bottom:12px; }
        .walkin-ai-area textarea { height:60px; resize:vertical; }
        .walkin-ai-btn { width:100%; padding:10px; border:none; border-radius:6px; background:linear-gradient(135deg,#f59e0b,#d97706); color:#fff; font-size:13px; font-weight:700; cursor:pointer; margin-bottom:10px; }
        .walkin-ai-btn:hover { filter:brightness(1.05); }
        .walkin-ai-btn:disabled { opacity:0.5; cursor:not-allowed; }
        .walkin-ai-result { background:#f0fdf4; border:1px solid #86efac; border-radius:6px; padding:10px; font-size:12px; margin-bottom:10px; display:none; }
        .walkin-ai-error { background:#fef2f2; border:1px solid #fca5a5; border-radius:6px; padding:10px; font-size:12px; color:#991b1b; margin-bottom:10px; display:none; }
        .walkin-row2 { display:flex; gap:10px; }
        .walkin-row2 > .walkin-field { flex:1; }

        /* プレビューモーダルのカスタマイズ */
        @keyframes previewSlideIn { from { opacity:0; transform:translateX(30px); } to { opacity:1; transform:translateX(0); } }
        @keyframes previewSlideOut { from { opacity:1; transform:translateX(0); } to { opacity:0; transform:translateX(30px); } }
        .my-preview-backdrop { display: none !important; }
        .my-preview-modal { pointer-events: none !important; background: transparent !important; }
        .my-preview-modal .modal-content {
            position: fixed !important; bottom: 20px !important; right: 20px !important;
            width: 360px !important; height: auto !important; max-height: 70vh !important;
            box-shadow: 0 12px 40px rgba(0,0,0,0.15) !important; pointer-events: auto !important;
            z-index: 999999 !important; background-color: #ffffff !important; margin: 0 !important;
            border: 1px solid #eef0f2 !important; border-radius: 12px !important;
            animation: previewSlideIn 0.3s ease-out both !important;
        }
        .my-preview-modal.preview-closing .modal-content { animation: previewSlideOut 0.25s ease-in both !important; }
        .my-preview-modal .modal-header { display: none !important; }
        .my-preview-modal .modal-footer { display: none !important; }
        .my-preview-modal .modal-body p { position: absolute !important; top: -9999px !important; opacity: 0 !important; }
        .my-preview-modal .modal-body .chat-message-text,
        .my-preview-modal .modal-body [class*="message"],
        .my-preview-modal .modal-body [class*="text-break"],
        .my-preview-modal .modal-body .avatars ~ * { white-space: pre-wrap !important; word-break: break-word !important; }
        .my-preview-modal .modal-body { font-size: 13px !important; }

        /* Gemini設定パネル */
        #gemini-config-panel {
            box-sizing: border-box !important; position: fixed !important; bottom: 85px !important; left: 12px !important;
            z-index: 9999999 !important; background: #ffffff !important; border: 1px solid #d1d5db !important;
            border-radius: 12px !important; padding: 16px !important; box-shadow: 0 10px 25px rgba(0,0,0,0.1) !important;
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif !important;
            width: 300px !important; transition: all 0.2s ease-in-out !important; pointer-events: auto !important;
        }
        #gemini-config-panel.collapsed {
            width: 32px !important; height: 32px !important; padding: 0 !important; overflow: hidden !important;
            cursor: pointer !important; opacity: 0 !important; background: #f8f9fa !important; border-radius: 50% !important;
        }
        body:has(#menu:hover) #gemini-config-panel.collapsed { opacity: 0.7 !important; }
        #gemini-config-panel.collapsed:hover { opacity: 1 !important; background: #ffffff !important; box-shadow: 0 0 0 3px rgba(0, 123, 255, 0.1) !important; }
        #gemini-config-panel.collapsed .config-content, #gemini-config-panel.collapsed .title-text { display: none !important; }
        #gemini-config-panel.collapsed .config-title { margin: 0 !important; padding: 0 !important; width: 100% !important; height: 100% !important; display: flex !important; justify-content: center !important; align-items: center !important; }
        #gemini-config-panel .toggle-icon { font-size: 22px !important; line-height: 1 !important; display: flex !important; align-items: center !important; justify-content: center !important; user-select: none !important; }
        #gemini-config-panel:not(.collapsed) .toggle-icon { color: #6b7280; font-size: 18px !important; }
        #gemini-config-panel.collapsed .toggle-icon { color: #4b5563 !important; }

        .config-title { font-size: 14px; font-weight: 600; color: #374151; margin-bottom: 12px; display: flex; justify-content: space-between; align-items: center; cursor: pointer; }
        .config-input { width: 100% !important; font-size: 12px !important; padding: 8px !important; margin-bottom: 10px !important; border: 1px solid #d1d5db !important; border-radius: 6px !important; display: block !important; outline: none !important; background: #f9fafb !important; }
        .config-btn { font-size: 12px !important; padding: 8px 14px !important; cursor: pointer !important; border-radius: 6px !important; border: none !important; background: #4b5563 !important; color: white !important; font-weight: 500 !important; }
        .config-btn:hover { background: #374151 !important; }
        .config-status { font-size: 11px !important; margin-top: 10px !important; padding: 8px !important; border-radius: 6px !important; display: none; text-align: center; }
        .config-section-label { font-size: 12px; font-weight: 600; color: #6b7280; margin: 14px 0 8px 0; padding-top: 12px; border-top: 1px solid #e5e7eb; }
        .config-section-label:first-of-type { margin-top: 0; padding-top: 0; border-top: none; }
        .portal-status { font-size: 11px; padding: 6px 8px; border-radius: 6px; margin-bottom: 8px; }

        /* APIキー未設定バナー */
        .api-key-banner {
            position: fixed !important; top: 10px !important; left: 50% !important; transform: translateX(-50%) !important;
            z-index: 10000000 !important; background: #fef3cd !important; border: 1px solid #ffc107 !important;
            color: #856404 !important; padding: 8px 16px !important; border-radius: 10px !important;
            font-size: 13px !important; font-weight: 500 !important; box-shadow: 0 4px 16px rgba(0,0,0,0.15) !important;
            display: flex !important; align-items: center !important; gap: 10px !important;
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif !important;
            max-width: 520px !important; line-height: 1.5 !important;
        }
        .api-key-banner button {
            background: #e0a800 !important; color: #fff !important; border: none !important;
            padding: 4px 12px !important; border-radius: 6px !important; cursor: pointer !important;
            font-size: 12px !important; font-weight: 600 !important; white-space: nowrap !important;
        }
        .api-key-banner button:hover { background: #c69500 !important; }
        .api-key-banner .banner-close {
            background: transparent !important; color: #856404 !important; font-size: 16px !important;
            padding: 0 4px !important; opacity: 0.6 !important; margin-left: 4px !important;
        }
        .api-key-banner .banner-close:hover { opacity: 1 !important; }

        /* 自動プレビュー中の不要UI非表示 */
        body.is-automating-preview .dropdown-menu, body.is-automating-preview .modal { opacity: 0 !important; pointer-events: none !important; }

        /* 定型文ボタンのデザイン */
        .my-template-btn {
            font-size: 13px !important; padding: 8px 16px !important; border-radius: 20px !important; font-weight: 600 !important;
            transition: all 0.2s ease !important; box-shadow: 0 2px 4px rgba(0,0,0,0.04) !important; border-width: 1px !important;
            border-style: solid !important; margin-right: 10px !important; margin-bottom: 10px !important; cursor: pointer !important;
            outline: none !important; display: inline-block !important; line-height: 1.4 !important; box-sizing: border-box !important;
            white-space: nowrap !important; overflow: hidden !important; text-overflow: ellipsis !important; vertical-align: middle !important;
        }
        .my-template-btn:hover { transform: translateY(-2px) !important; box-shadow: 0 4px 8px rgba(0,0,0,0.12) !important; filter: brightness(0.95) !important; }
        .my-template-btn.dragging { opacity: 0.5 !important; transform: scale(0.95) !important; }

        /* AI関連ボタン状態 */
        .btn-ai-processing { background-color: #f59e0b !important; color: white !important; border-color: #d97706 !important; pointer-events: none !important; cursor: not-allowed !important; opacity: 0.8; }
        .btn-ai-limited { background-color: #dc3545 !important; color: white !important; border-color: #c82333 !important; opacity: 0.9; cursor: pointer !important; }

        /* AIサジェスト・バッジ */
        @keyframes suggest-glow { 0% { box-shadow: 0 0 0 0 rgba(245, 158, 11, 0.7); } 50% { box-shadow: 0 0 0 8px rgba(245, 158, 11, 0); } 100% { box-shadow: 0 0 0 0 rgba(245, 158, 11, 0); } }
        .btn-suggested { animation: suggest-glow 2s infinite !important; border-color: #f59e0b !important; position: relative !important; overflow: visible !important; z-index: 10; }
        .btn-suggested::after { content: '✨'; position: absolute; top: -10px; right: -6px; background: #f59e0b; color: white; font-size: 11px; padding: 2px 4px; border-radius: 50%; box-shadow: 0 2px 4px rgba(0,0,0,0.2); animation: none !important; pointer-events: none; }

        @keyframes warning-glow { 0% { box-shadow: 0 0 0 0 rgba(239, 68, 68, 0.7); } 50% { box-shadow: 0 0 0 8px rgba(239, 68, 68, 0); } 100% { box-shadow: 0 0 0 0 rgba(239, 68, 68, 0); } }
        .btn-suggested-warning { animation: warning-glow 2s infinite !important; border-color: #ef4444 !important; background-color: #fef2f2 !important; color: #991b1b !important; position: relative !important; overflow: visible !important; z-index: 10; }
        .btn-suggested-warning::after { content: '⚠️ 被り注意'; position: absolute; top: -12px; right: -8px; background: #ef4444; color: white; font-size: 10px; padding: 2px 6px; border-radius: 10px; font-weight: bold; box-shadow: 0 2px 4px rgba(0,0,0,0.2); animation: none !important; white-space: nowrap; pointer-events: none; }

        /* 案内目安時間のバッジ */
        .has-time-badge { position: relative !important; overflow: visible !important; z-index: 10; }
        .has-time-badge::before {
            content: '✨ ' attr(data-suggested-time) '〜';
            position: absolute; top: -12px; left: -8px; background: #0ea5e9; color: white; font-size: 10px;
            padding: 2px 6px; border-radius: 10px; font-weight: bold; box-shadow: 0 2px 4px rgba(0,0,0,0.2);
            animation: none !important; white-space: nowrap; pointer-events: none;
        }

        /* 話題のキャスト予約状況ポップアップパネル */
        #target-cast-schedule-panel {
            position: absolute; bottom: calc(100% + 45px); left: 15px; right: 15px;
            border-style: solid; border-width: 1px; border-radius: 8px;
            padding: 12px 16px; box-shadow: 0 4px 15px rgba(0,0,0,0.08);
            font-size: 13px; z-index: 102;
            pointer-events: auto; opacity: 0; transform: translateY(8px) scale(0.96);
            transition: opacity 0.35s ease, transform 0.35s cubic-bezier(0.16, 1, 0.3, 1), visibility 0.35s;
            visibility: hidden;
            max-height: 40vh; overflow-y: auto;
        }
        #target-cast-schedule-panel.show {
            opacity: 1; transform: translateY(0) scale(1); visibility: visible;
        }
        .target-schedule-row {
            display: flex; justify-content: space-between; align-items: center; margin-bottom: 6px;
            color: #4b5563; border-bottom-style: dashed; border-bottom-width: 1px; padding-bottom: 6px;
            cursor: pointer; transition: all 0.2s; border-radius: 4px; padding: 4px; margin: 0 -4px;
        }
        .target-schedule-row:hover { transform: translateY(-1px); box-shadow: 0 2px 4px rgba(0,0,0,0.05); filter: brightness(0.97); }
        .target-schedule-row:last-child { border-bottom: none; margin-bottom: 0; padding-bottom: 0; }

        /* カスタムモーダル共通 */
        .my-custom-overlay { position: fixed; top: 0; left: 0; width: 100vw; height: 100vh; background: rgba(0,0,0,0.5); z-index: 99999999; display: flex; align-items: center; justify-content: center; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; }
        .my-custom-modal { background: white; border-radius: 12px; padding: 24px; width: 400px; max-width: 90%; box-shadow: 0 20px 25px -5px rgba(0, 0, 0, 0.1), 0 10px 10px -5px rgba(0, 0, 0, 0.04); }
        .my-custom-modal h3 { margin-top: 0; font-size: 18px; color: #111827; display: flex; align-items: center; gap: 8px; margin-bottom: 16px;}
        .my-custom-modal p { color: #4b5563; font-size: 14px; line-height: 1.5; white-space: pre-wrap; margin-bottom: 20px; }
        .my-modal-btns { display: flex; justify-content: flex-end; gap: 12px; }
        .my-btn-cancel { background: #f3f4f6; color: #374151; border: none; padding: 8px 16px; border-radius: 6px; cursor: pointer; font-weight: 500; }
        .my-btn-cancel:hover { background: #e5e7eb; }
        .my-btn-danger { background: #ef4444; color: white; border: none; padding: 8px 16px; border-radius: 6px; cursor: pointer; font-weight: 500; }
        .my-btn-danger:hover { background: #dc2626; }

        /* 予約管理パネル(カード型レイアウト) */
        .res-manager-modal { width: 1200px !important; max-width: 96vw !important; max-height: 90vh !important; display: flex !important; flex-direction: column !important; overflow: hidden !important; }
        .cast-manager-modal { width: 650px !important; max-width: 95% !important; }

        .res-day-group { margin-bottom: 24px; padding: 12px; border-radius: 8px; }
        .res-day-group[data-day="today"] { background-color: #fff7ed; }
        .res-day-group[data-day="tomorrow"] { background-color: #eff6ff; }
        .res-day-group[data-day="other"] { background-color: #f9fafb; }
        .res-day-header { font-weight: 700; font-size: 15px; color: #111827; padding-bottom: 8px; margin-bottom: 12px; border-bottom: 2px solid #e5e7eb; display: flex; align-items: center; gap: 6px; }

        .res-cast-grid { display: grid; grid-template-columns: repeat(4, 1fr); gap: 10px; }

        .res-cast-block { background: #f9fafb; border: 1px solid #e5e7eb; border-radius: 8px; padding: 8px 10px; box-shadow: 0 1px 2px rgba(0,0,0,0.02); min-width: 0; overflow: hidden; }
        .res-cast-header { font-weight: 600; font-size: 13px; color: #4b5563; margin-bottom: 8px; padding-bottom: 6px; border-bottom: 1px dashed #d1d5db; display: flex; align-items: center; gap: 4px; flex-wrap: nowrap; overflow: hidden; }
        .res-cast-header > span:first-child { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex: 1; min-width: 0; }

        .res-cards { display: flex; flex-direction: column; gap: 8px; }

        .res-card { position: relative; background: #ffffff; border: 1px solid #d1d5db; border-radius: 6px; padding: 8px 10px; box-shadow: 0 1px 2px rgba(0,0,0,0.05); transition: all 0.2s; cursor: pointer; }
        .res-card:hover { border-color: #9ca3af; transform: translateY(-1px); box-shadow: 0 4px 8px rgba(0,0,0,0.1); }

        .res-card.is-past { background-color: #f3f4f6; opacity: 0.4; border-color: #d1d5db; }
        .res-card.is-double { border: 2px solid #ef4444 !important; background-color: #fff1f2 !important; }
        .res-double-badge { display:inline-block; background:#ef4444; color:white; font-size:10px; font-weight:bold; padding:1px 5px; border-radius:3px; margin-bottom:4px; }
        .res-card.is-past .res-card-time { text-decoration: line-through; }
        .res-card.is-past .res-card-cust { text-decoration: line-through; }
        .res-card.is-active { background-color: #e0f2fe; border-color: #38bdf8; border-width: 2px; }
        .res-card.is-warning { background-color: #fef9c3; border-color: #f59e0b; }

        .status-badge { display: inline-block; padding: 2px 4px; border-radius: 4px; font-size: 10px; font-weight: bold; white-space: nowrap; transition: all 0.2s; }
        .status-badge.modal-status-toggle:hover { filter: brightness(0.9); transform: scale(1.05); }
        .day-add-btn, .cast-add-btn { margin-left: auto; background: none; border: 1px solid #d1d5db; border-radius: 4px; padding: 1px 10px; cursor: pointer; font-size: 16px; color: #6b7280; line-height: 1.4; flex-shrink: 0; }
        .day-add-btn:hover, .cast-add-btn:hover { background: rgba(0,0,0,0.06); color: #111827; }
        .day-inline-form, .cast-inline-form { display:none; background:#f3f4f6; border-radius:6px; padding:10px; margin-bottom:10px; }
        .day-inline-form .dif-row, .cast-inline-form .cif-row { display:flex; gap:6px; flex-wrap:wrap; align-items:center; }
        .day-inline-form input, .day-inline-form select,
        .cast-inline-form input, .cast-inline-form select { border:1px solid #d1d5db; border-radius:4px; padding:5px 8px; font-size:12px; background:white; box-sizing:border-box; }
        .day-inline-form .dif-submit, .cast-inline-form .cif-submit { background:#10b981; color:white; border:none; border-radius:4px; padding:5px 12px; font-size:12px; cursor:pointer; white-space:nowrap; }
        .day-inline-form .dif-cancel, .cast-inline-form .cif-cancel { background:#e5e7eb; color:#374151; border:none; border-radius:4px; padding:5px 10px; font-size:12px; cursor:pointer; }
        .target-status-toggle { transition: all 0.2s; display: inline-block; }
        .target-status-toggle:hover { filter: brightness(0.9); transform: scale(1.1); }

        .badge-past { background: #9ca3af; color: white; }
        .badge-active { background: #3b82f6; color: white; box-shadow: 0 0 8px rgba(59,130,246,0.4); }
        .badge-confirmed { background: #10b981; color: white; }
        .badge-waiting { background: #e5e7eb; color: #4b5563; }
        .badge-warning { background: #f59e0b; color: white; animation: pulse-warn 1.5s infinite; }
        @keyframes pulse-warn { 0% { opacity: 1; } 50% { opacity: 0.6; } 100% { opacity: 1; } }

        .res-card-time { font-size: 13px; font-weight: 700; color: #374151; margin-bottom: 4px; display:flex; align-items: center; justify-content: flex-start; padding-right: 24px; flex-wrap: wrap; gap: 4px;}

        .res-card-dur { font-size: 12px; color: #4b5563; background: #f3f4f6; padding: 2px 6px; border-radius: 4px; font-weight: 600; white-space: nowrap; border: 1px solid #e5e7eb;}
        .res-card-dur.nom-p { background: #fdf2f8; color: #be185d; border-color: #fbcfe8; }
        .res-card-dur.nom-n { background: #ecfdf5; color: #047857; border-color: #a7f3d0; }

        .res-card-cust { font-size: 12px; color: #1f2937; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; font-weight: 600; flex: 1; min-width: 0; margin-right: 6px;}

        .res-card-del { position: absolute; top: 6px; right: 6px; background: #f3f4f6; color: #9ca3af; border: none; border-radius: 4px; width: 20px; height: 20px; font-size: 14px; display: flex; align-items: center; justify-content: center; cursor: pointer; transition: all 0.2s; padding: 0; line-height: 1;}
        .res-card-del:hover { background: #fee2e2; color: #ef4444; }

        .res-gap-indicator { display: flex; align-items: center; justify-content: center; margin: -3px 0; position: relative; z-index: 1; pointer-events: none; }
        .res-gap-line { flex: 1; border-bottom: 1px dashed #d1d5db; margin: 0 6px; }
        .res-gap-text { background: #f3f4f6; color: #4b5563; padding: 1px 8px; border-radius: 12px; font-size: 10px; font-weight: 700; border: 1px solid #d1d5db; box-shadow: 0 1px 2px rgba(0,0,0,0.02); }

        /* 空き枠選択バー */
        .gap-slot-bar {
            margin: 2px 0; padding: 3px 8px; border-radius: 4px; cursor: pointer;
            display: flex; align-items: center; justify-content: space-between;
            background: #f9fafb; border: 1px dashed #d1d5db; color: #6b7280;
            font-size: 10px; font-weight: 500; transition: all 0.12s ease;
            pointer-events: auto;
        }
        .gap-slot-bar:hover { background: #f0fdf4; border-color: #86efac; color: #166534; }
        .gap-slot-bar.selected { background: #f0fdf4; border: 1px solid #22c55e; color: #166534; font-weight: 700; }
        .gap-slot-bar .gap-slot-label { display: flex; align-items: center; gap: 4px; }
        .gap-slot-bar .gap-slot-badge { font-size: 9px; padding: 0px 4px; border-radius: 3px; background: #e5e7eb; border: 1px solid #d1d5db; white-space: nowrap; }
        .gap-slot-bar.selected .gap-slot-badge { background: #bbf7d0; border-color: #86efac; }
        .gap-slot-bar .gap-slot-select { font-size: 10px; opacity: 0.6; white-space: nowrap; }
        .gap-slot-bar.selected .gap-slot-select { opacity: 1; font-weight: 800; color: #16a34a; }

        .interval-btn { padding: 2px 6px; border-radius: 4px; font-size: 10px; font-weight: 600; cursor: pointer; border: 1px solid transparent; transition: all 0.2s; outline: none; }
        .interval-btn.add { background: #dcfce7; color: #065f46; border-color: #a7f3d0; }
        .interval-btn.add:hover { background: #bbf7d0; }
        .interval-btn.sub { background: #fee2e2; color: #991b1b; border-color: #fecaca; }
        .interval-btn.sub:hover { background: #fecaca; }
        .interval-btn.reset { background: #f3f4f6; color: #4b5563; border-color: #d1d5db; }
        .interval-btn.reset:hover { background: #e5e7eb; }

        /* 予約確定トースト通知（右上） */
        .res-confirm-toast {
            position: fixed; top: 20px; right: 20px; z-index: 9999999;
            background: #065f46; color: #fff; padding: 10px 16px; border-radius: 10px;
            font-size: 13px; font-weight: 500; box-shadow: 0 4px 16px rgba(0,0,0,0.25);
            opacity: 1; transition: opacity 0.5s ease; pointer-events: none;
            display: flex; align-items: center; gap: 8px; max-width: 320px;
        }

        /* 自動入力トースト通知 */
        .auto-insert-toast {
            position: fixed; bottom: 80px; right: 20px; z-index: 9999999;
            background: #1f2937; color: #fff; padding: 10px 16px; border-radius: 10px;
            font-size: 13px; font-weight: 500; box-shadow: 0 4px 16px rgba(0,0,0,0.25);
            opacity: 1; transition: opacity 0.5s ease; pointer-events: none;
            display: flex; align-items: center; gap: 8px;
        }
        /* テキストエリア自動入力フラッシュ */
        .textarea-ai-flash { background-color: #fef3c7 !important; transition: background-color 1s ease !important; }
        .textarea-ai-flash-clear { background-color: '' !important; transition: background-color 1s ease !important; }


        .res-form { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; background: #f9fafb; padding: 12px; border-radius: 8px; margin-bottom: 12px; border: 1px solid #e5e7eb;}
        .res-form input, .res-form select { border: 1px solid #d1d5db; padding: 6px; border-radius: 4px; font-size: 12px; width: 100%; box-sizing: border-box; }

        .res-table { width: 100%; border-collapse: collapse; margin-bottom: 16px; font-size: 13px; white-space: nowrap; }
        .res-table th { background: #f9fafb; padding: 8px 12px; text-align: left; border-bottom: 1px solid #e5e7eb; color: #6b7280; font-weight: 600; }
        .res-table td { padding: 8px 12px; border-bottom: 1px solid #e5e7eb; color: #111827; }
        .res-table tr:hover { background: #f9fafb; }
        .res-delete-btn { background: #fee2e2; color: #dc2626; border: none; padding: 4px 8px; border-radius: 4px; font-size: 11px; cursor: pointer; }
        .res-delete-btn:hover { background: #fecaca; }

        /* 満了トグルボタン */
        .fully-booked-toggle { font-size: 10px; font-weight: bold; padding: 2px 6px; border-radius: 4px; cursor: pointer; border: none; white-space: nowrap; transition: all 0.2s; flex-shrink: 0; }
        .fully-booked-toggle.is-available { background: #d1fae5; color: #047857; }
        .fully-booked-toggle.is-available:hover { background: #a7f3d0; }
        .fully-booked-toggle.is-full { background: #fee2e2; color: #dc2626; box-shadow: 0 0 0 2px #fca5a5; }
        .fully-booked-toggle.is-full:hover { background: #fecaca; }
        .fully-booked-toggle.is-off-hours { background: #e5e7eb; color: #6b7280; cursor: default; opacity: 0.7; }
        .fully-booked-toggle.is-off-hours:hover { background: #d1d5db; }

        /* シフト入力エリア */
        .shift-input-row { display:flex; align-items:center; gap:3px; font-size:11px; color:#6b7280; flex-wrap:nowrap; margin: 4px 0 6px; overflow:hidden; }
        .shift-input-row input[type="time"] { border:1px solid #d1d5db; border-radius:4px; padding:2px 2px; font-size:11px; width:68px; flex-shrink:0; min-width:0; }
        .shift-save-btn { background:#3b82f6; color:white; border:none; border-radius:4px; padding:2px 6px; font-size:11px; cursor:pointer; white-space:nowrap; flex-shrink:0; }
        .shift-save-btn:hover { background:#2563eb; }
        .shift-unregistered-badge { background:#fef3c7; color:#92400e; border:1px solid #fde68a; border-radius:4px; font-size:10px; font-weight:bold; padding:1px 4px; white-space:nowrap; flex-shrink:0; }
        .shift-time-label { font-size:12px; font-weight:600; color:#374151; white-space:nowrap; }

        /* コース時間警告 */
        .dur-warn { color:#dc2626; font-size:11px; font-weight:bold; padding:2px 6px; background:#fee2e2; border-radius:4px; margin-top:2px; display:none; width:100%; box-sizing:border-box; }

        /* 満了解除トースト */
        .status-revert-toast { position:fixed; top:60px; right:20px; z-index:9999999; background:#d97706; color:#fff; padding:10px 16px; border-radius:10px; font-size:13px; font-weight:500; box-shadow:0 4px 16px rgba(0,0,0,0.25); opacity:1; transition:opacity 0.6s ease; pointer-events:none; max-width:320px; }
        /* シフト超過警告トースト */
        .shift-warn-toast { position:fixed; top:90px; right:20px; z-index:9999999; background:#b45309; color:#fff; padding:10px 16px; border-radius:10px; font-size:13px; font-weight:500; box-shadow:0 4px 16px rgba(0,0,0,0.25); opacity:1; transition:opacity 0.6s ease; pointer-events:none; max-width:300px; }

        /* チャット文字倍率コントロール */
        /* 左サイドバー リサイズハンドル */
        #sidebar-resize-handle {
            position: absolute; top: 0; right: -3px; width: 6px; height: 100%;
            cursor: col-resize; z-index: 10000; background: transparent;
            transition: background 0.15s;
        }
        #sidebar-resize-handle:hover, #sidebar-resize-handle.dragging {
            background: rgba(59, 130, 246, 0.4);
        }
        #sidebar-resize-handle::after {
            content: ''; position: absolute; top: 50%; right: 1px; transform: translateY(-50%);
            width: 3px; height: 30px; border-radius: 2px; background: #d1d5db;
            transition: background 0.15s;
        }
        #sidebar-resize-handle:hover::after, #sidebar-resize-handle.dragging::after {
            background: #3b82f6;
        }

        #chat-zoom-control {
            position: fixed; top: 68px; right: 20px; z-index: 9999998;
            display: flex; align-items: center; gap: 2px;
            background: rgba(255,255,255,0.92); border: 1px solid #d1d5db; border-radius: 20px;
            padding: 2px 6px; box-shadow: 0 2px 8px rgba(0,0,0,0.08);
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
            font-size: 11px; color: #4b5563; user-select: none; backdrop-filter: blur(4px);
            transition: top 0.15s ease, right 0.15s ease;
        }
        #chat-zoom-control .zoom-btn {
            width: 20px; height: 20px; border: 1px solid #d1d5db; border-radius: 50%;
            background: #f9fafb; color: #374151; font-size: 13px; font-weight: 700;
            display: flex; align-items: center; justify-content: center;
            cursor: pointer; transition: all 0.15s; padding: 0; line-height: 1;
        }
        #chat-zoom-control .zoom-btn:hover { background: #e5e7eb; border-color: #9ca3af; }
        #chat-zoom-control .zoom-value {
            min-width: 32px; text-align: center; font-weight: 600; font-size: 11px;
            cursor: pointer; padding: 2px 0; border-radius: 4px; transition: background 0.15s;
        }
        #chat-zoom-control .zoom-value:hover { background: #f3f4f6; }
        #chat-zoom-control .zoom-label { font-size: 10px; color: #9ca3af; margin-right: 2px; }

        /* ───── 左ナビメニュー折りたたみ（ホバーで展開） ───── */
        #menu {
            flex: 0 0 0px !important;
            width: 0px !important;
            min-width: 0 !important;
            max-width: 0px !important;
            overflow: visible !important;
            position: relative !important;
            z-index: 10001 !important;
            padding: 0 !important;
        }
        #menu::after {
            content: '' !important;
            position: absolute !important;
            top: 0 !important;
            left: 0 !important;
            width: 18px !important;
            height: 100% !important;
        }
        #menu > nav {
            width: 0px !important;
            height: 100% !important;
            overflow: hidden !important;
            white-space: nowrap !important;
            transition: width 0.3s ease, box-shadow 0.3s ease !important;
            background: #fff !important;
            position: relative !important;
            z-index: 10001 !important;
        }
        #menu:hover > nav,
        body:has(#gemini-config-panel:hover) #menu > nav,
        body:has(#gemini-config-panel:not(.collapsed)) #menu > nav {
            width: 52px !important;
            box-shadow: 4px 0 12px rgba(0,0,0,0.1) !important;
            overflow: hidden auto !important;
        }
        /* サブメニューが開いたら（aria-expanded）全幅に広げる */
        #menu:hover > nav:has([aria-expanded="true"]),
        body:has(#gemini-config-panel:hover) #menu > nav:has([aria-expanded="true"]),
        body:has(#gemini-config-panel:not(.collapsed)) #menu > nav:has([aria-expanded="true"]) {
            width: 220px !important;
        }
        #menu > a.nav-btn-expand {
            display: none !important;
        }
        #menu .nav-btn-text,
        #menu .nav-sub .nav-link,
        #menu .nav-sub .nav-sub-title {
            opacity: 0 !important;
            white-space: nowrap !important;
        }
        /* サブメニュー展開時にテキストを表示 */
        #menu:hover > nav:has([aria-expanded="true"]) .nav-btn-text,
        #menu:hover > nav:has([aria-expanded="true"]) .nav-sub .nav-link,
        #menu:hover > nav:has([aria-expanded="true"]) .nav-sub .nav-sub-title,
        body:has(#gemini-config-panel:hover) #menu > nav:has([aria-expanded="true"]) .nav-btn-text,
        body:has(#gemini-config-panel:hover) #menu > nav:has([aria-expanded="true"]) .nav-sub .nav-link,
        body:has(#gemini-config-panel:hover) #menu > nav:has([aria-expanded="true"]) .nav-sub .nav-sub-title,
        body:has(#gemini-config-panel:not(.collapsed)) #menu > nav:has([aria-expanded="true"]) .nav-btn-text,
        body:has(#gemini-config-panel:not(.collapsed)) #menu > nav:has([aria-expanded="true"]) .nav-sub .nav-link,
        body:has(#gemini-config-panel:not(.collapsed)) #menu > nav:has([aria-expanded="true"]) .nav-sub .nav-sub-title {
            opacity: 1 !important;
        }

        /* ───── ヘッダー折りたたみ（ホバーで展開） ───── */
        #header {
            max-height: 6px !important;
            overflow: hidden !important;
            transition: max-height 0.3s ease, opacity 0.15s ease !important;
            position: relative !important;
            z-index: 10002 !important;
            opacity: 0 !important;
        }
        #header::after {
            content: '' !important;
            position: absolute !important;
            left: 0 !important;
            right: 0 !important;
            top: 0 !important;
            height: 48px !important;
            z-index: 10001 !important;
        }
        #header:hover {
            max-height: 120px !important;
            opacity: 1 !important;
            overflow: visible !important;
        }

        /* ───── アカウント背景色オーバーレイ ───── */
        #account-bg-tint-overlay {
            position: fixed !important;
            top: 0 !important; left: 0 !important;
            width: 100vw !important; height: 100vh !important;
            pointer-events: none !important;
            z-index: 9999 !important;
            transition: background-color 0.5s ease !important;
        }
        .account-color-picker {
            display: flex !important; gap: 6px !important;
            flex-wrap: wrap !important; margin-top: 6px !important;
        }
        .account-color-swatch {
            width: 26px !important; height: 26px !important;
            border-radius: 50% !important;
            border: 2px solid #d1d5db !important;
            cursor: pointer !important;
            transition: all 0.15s ease !important;
            box-sizing: border-box !important;
        }
        .account-color-swatch:hover {
            transform: scale(1.15) !important;
            box-shadow: 0 2px 6px rgba(0,0,0,0.2) !important;
        }
        .account-color-swatch.selected {
            border-color: #3b82f6 !important;
            border-width: 3px !important;
            box-shadow: 0 0 0 2px rgba(59,130,246,0.3) !important;
        }
    `;
    document.head.appendChild(style);
};

// ==========================================
// 【2】データ処理ロジック (キャスト・予約)
// ==========================================

const parseReservationText = (text, customerName, customerId, strictMode = false, chatHref = "") => {
    try {
        let dateMatch, timeMatch, durationMatch, rawCastLine;

        let messageYear = new Date().getFullYear();
        let messageMonth = new Date().getMonth() + 1;
        const dateContextMatch = text.match(/\[DATE:(20\d{2})\/(\d{1,2})\]/);
        if (dateContextMatch) {
            messageYear = parseInt(dateContextMatch[1], 10);
            messageMonth = parseInt(dateContextMatch[2], 10);
        }

        // 各フィールドを1行のコンテンツから抽出するサブ関数
        const tryExtractFields = (content, line) => {
            // 日付: N月M日 / 今日・本日 / 明日
            if (!dateMatch) {
                const dMatch = content.match(/(\d+)[\s　]*月[\s　]*(\d+)[\s　]*日/);
                if (dMatch) { dateMatch = dMatch; return; }
                if (/今日|本日/.test(content)) {
                    const now = new Date();
                    dateMatch = [null, now.getMonth() + 1, now.getDate()];
                    return;
                }
                if (/明日/.test(content)) {
                    const tmr = new Date(); tmr.setDate(tmr.getDate() + 1);
                    dateMatch = [null, tmr.getMonth() + 1, tmr.getDate()];
                    return;
                }
            }
            // 時刻: HH:MM / HH時MM分 / HH時半 / HH時
            if (!timeMatch) {
                const t1 = content.match(/(\d{1,2})[:：](\d{2})/);
                if (t1) { timeMatch = t1; return; }
                const t2 = content.match(/(\d{1,2})時(\d{1,2})分/);
                if (t2) { timeMatch = t2; return; }
                const t3 = content.match(/(\d{1,2})時半/);
                if (t3) { timeMatch = [null, t3[1], '30']; return; }
                const t4 = content.match(/^(\d{1,2})時$/);
                if (t4) { timeMatch = [null, t4[1], '0']; return; }
            }
            // 時間（分）: N時間M分 / N時間 / N分
            if (!durationMatch) {
                const hr = content.match(/(\d+)時間(?:(\d+)分)?/);
                if (hr) {
                    const mins = parseInt(hr[1], 10) * 60 + (hr[2] ? parseInt(hr[2], 10) : 0);
                    durationMatch = `■ ${mins}分`;
                    return;
                }
                const dm = content.match(/(\d+)[\s　]*分/);
                if (dm) { durationMatch = line; return; }
            }
            // キャスト行（上記どれにも該当しなければキャスト名として扱う）
            // LINEシステム文字列・長すぎる行・区切り線は除外
            const isLineSystemText = /LINE|ニックネーム|ご予約|未読|既読|Enterで送信|ブロック|友だち|フォロー|スタンプ|タイムライン/.test(content);
            const isSeparator = /^---$/.test(content) || /^\[DATE:/.test(content);
            const isTooLong = content.length > 20; // キャスト名は通常20文字未満
            if (!rawCastLine && content.length > 0 && !isLineSystemText && !isSeparator && !isTooLong) rawCastLine = content;
        };

        const lines = text.split('\n');

        // 1stパス: ■ ありの行のみ
        for (let line of lines) {
            line = line.trim();
            if (!line.startsWith('■')) continue;
            tryExtractFields(line.replace(/^■[\s　]*/, ''), line);
        }

        // 2ndパス: ■ なし行も試みる（1stで揃わなかったフィールドを補完）
        // strictMode=true のとき（自動保存パス）は 2ndパスをスキップ → 顧客メッセージの誤検知を防ぐ
        if (!strictMode && (!dateMatch || !timeMatch || !durationMatch || !rawCastLine)) {
            for (let line of lines) {
                line = line.trim();
                if (!line || line.startsWith('■')) continue;
                tryExtractFields(line, line);
            }
        }

        if (dateMatch && timeMatch && rawCastLine && durationMatch) {
            const startTime = parseDateFromContext(
                messageYear, messageMonth,
                parseInt(dateMatch[1], 10), parseInt(dateMatch[2], 10),
                parseInt(timeMatch[1], 10), parseInt(timeMatch[2], 10)
            );

            let duration = 0;
            const durMatch = durationMatch.match(/(\d+)[\s　]*分/);
            if (durMatch) duration = parseInt(durMatch[1], 10);

            const bonusMatch = durationMatch.match(/コース[\s　]*\+[\s　]*(\d+)[\s　]*分/);
            if (bonusMatch) duration += parseInt(bonusMatch[1], 10);
            const endTime = startTime + duration * 60000;

            let nomType = "";
            if (rawCastLine.includes("本指名")) nomType = "N";
            else if (rawCastLine.includes("初指名")) nomType = "P";

            if (!nomType) {
                if (text.includes("本指名")) nomType = "N";
                else if (text.includes("初指名")) nomType = "P";
            }

            const { cleanName } = parseCastName(rawCastLine);

            return {
                id: (customerId || customerName) + "_" + startTime,
                customerId: customerId || customerName,
                customerName: customerName,
                castName: cleanName,
                nomType: nomType,
                startTime: startTime,
                endTime: endTime,
                duration: duration,
                isConfirmed: false,
                chatHref: chatHref || ""
            };
        }
    } catch (e) { console.error("予約パースエラー:", e); }
    return null;
};

// Gemini AIフォールバック付きパーサー（通常パースが失敗した場合にGeminiで補完）
const parseReservationTextWithFallback = async (text, customerName, customerId) => {
    const result = parseReservationText(text, customerName, customerId);
    if (result) return result;

    try {
        const [apiKey, model] = await Promise.all([storageGet('GEMINI_API_KEY'), storageGet('GEMINI_MODEL')]);
        if (!apiKey || !model) { showApiKeyMissingBanner(); return null; }

        const now = new Date();
        const prompt = `以下は飲食店・キャバクラ等の予約確定メッセージです。予約情報を抽出してください。

テキスト:
${text}

今日の日付: ${now.getFullYear()}/${now.getMonth()+1}/${now.getDate()}

以下の形式のみで回答してください（不明な場合はUNKNOWN）:
DATE: MM/DD
TIME: HH:MM
DURATION: NNN
CAST: キャスト名（さん不要）
NOM_TYPE: N（本指名）/P（初指名）/なし`;

        const res = await fetch(`https://generativelanguage.googleapis.com/v1beta/models/${model}:generateContent?key=${apiKey}`, {
            method: 'POST', headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify({ contents: [{ parts: [{ text: prompt }] }], generationConfig: { temperature: 0.0 } })
        });
        if (!res.ok) return null;
        const data = await res.json();
        const aiText = data.candidates?.[0]?.content?.parts?.[0]?.text?.trim() || "";

        const dateM = aiText.match(/DATE:\s*(\d{1,2})\/(\d{1,2})/);
        const timeM = aiText.match(/TIME:\s*(\d{1,2}):(\d{2})/);
        const durM  = aiText.match(/DURATION:\s*(\d+)/);
        const castM = aiText.match(/CAST:\s*(.+)/);
        const nomM  = aiText.match(/NOM_TYPE:\s*([^\n]+)/);

        if (!dateM || !timeM || !durM || !castM || castM[1].trim() === 'UNKNOWN') return null;

        const startTime = parseDateFromContext(
            now.getFullYear(), now.getMonth() + 1,
            parseInt(dateM[1], 10), parseInt(dateM[2], 10),
            parseInt(timeM[1], 10), parseInt(timeM[2], 10)
        );
        const duration = parseInt(durM[1], 10);
        const endTime = startTime + duration * 60000;

        let nomType = "";
        if (nomM) {
            const nv = nomM[1].trim();
            if (nv.startsWith('N')) nomType = 'N';
            else if (nv.startsWith('P')) nomType = 'P';
        }
        const castRaw = castM[1].trim();
        const { cleanName } = parseCastName(castRaw);

        console.log('🤖 Geminiフォールバックでパース成功:', castRaw);
        return {
            id: (customerId || customerName) + "_" + startTime,
            customerId: customerId || customerName,
            customerName: customerName,
            castName: cleanName || castRaw,
            nomType: nomType,
            startTime: startTime,
            endTime: endTime,
            duration: duration,
            isConfirmed: false,
            chatHref: chatHref || ""
        };
    } catch (e) {
        console.error("Geminiフォールバックエラー:", e);
        return null;
    }
};

const checkDoubleBooking = async (newRes) => {
    const saved = await storageGet('LINE_RESERVATIONS', []);
    const newCastInfo = parseCastName(newRes.castName);

    for (const res of saved) {
        if (res.endTime < Date.now()) continue;

        const savedCastInfo = parseCastName(res.castName);
        let isSameCast = false;
        if (savedCastInfo.noStr && newCastInfo.noStr && savedCastInfo.noStr === newCastInfo.noStr) {
            isSameCast = true;
        } else if (res.castName === newRes.castName) {
            isSameCast = true;
        }

        const isSameCustomer = (newRes.customerId === res.customerId || (!newRes.customerId && newRes.customerName === res.customerName));

        if (newRes.startTime < res.endTime && newRes.endTime > res.startTime) {
            if (isSameCast) {
                if (isSameCustomer) {
                    continue;
                } else {
                    return { type: 'cast', conflictRes: res };
                }
            } else {
                if (isSameCustomer) {
                    return { type: 'customer', conflictRes: res };
                }
            }
        }
    }
    return null;
};

const saveReservationToStorage = async (newRes) => {
    let saved = await storageGet('LINE_RESERVATIONS', []);
    const newCastInfo = parseCastName(newRes.castName);

    saved = saved.filter(r => {
        if (r.endTime < Date.now() - 86400000) return false;

        const isSameCustomer = (r.customerId || r.customerName) === (newRes.customerId || newRes.customerName);
        const savedCastInfo = parseCastName(r.castName);
        const isSameCast = (savedCastInfo.noStr && newCastInfo.noStr && savedCastInfo.noStr === newCastInfo.noStr) || r.castName === newRes.castName;

        if (isSameCustomer && isSameCast && r.endTime > Date.now()) {
            return false;
        }
        return true;
    });

    saved = saved.filter(r => r.id !== newRes.id);
    saved.push(newRes);

    await storageSet('LINE_RESERVATIONS', saved);
};

// 予約確定トースト表示（右上、3.5秒でフェードアウト）
const showReservationToast = (res) => {
    if (syncRunning) return; // 同期中は個別トーストを抑制
    const existing = document.querySelector('.res-confirm-toast');
    if (existing) existing.remove();

    const dateStr = formatTimeRange(res.startTime, res.endTime);
    const dateObj = new Date(res.startTime);
    const dayLabel = `${dateObj.getMonth()+1}/${dateObj.getDate()}`;
    const toast = document.createElement('div');
    toast.className = 'res-confirm-toast';
    toast.innerHTML = `✅ 予約情報を抽出しました<br><span style="font-size:11px; opacity:0.85;">${dayLabel} ${dateStr} / ${res.castName}</span>`;
    document.body.appendChild(toast);

    setTimeout(() => { toast.style.opacity = '0'; }, 3000);
    setTimeout(() => { toast.remove(); }, 3600);
};

// 満了解除トースト（予約削除時の自動復帰通知）
const showStatusRevertToast = (castName) => {
    const existing = document.querySelector('.status-revert-toast');
    if (existing) existing.remove();
    const toast = document.createElement('div');
    toast.className = 'status-revert-toast';
    toast.textContent = `🔓 ${castName} の予約が削除されたため、ステータスを受付中に戻しました`;
    document.body.appendChild(toast);
    setTimeout(() => { toast.style.opacity = '0'; }, 3500);
    setTimeout(() => { toast.remove(); }, 4200);
};

// シフト超過警告トースト（AI抽出後）
const showShiftWarningToast = (castName, warnMsg) => {
    const existing = document.querySelector('.shift-warn-toast');
    if (existing) existing.remove();
    const toast = document.createElement('div');
    toast.className = 'shift-warn-toast';
    toast.innerHTML = `⚠️ ${castName}<br><span style="font-size:11px; opacity:0.9;">${warnMsg}</span>`;
    document.body.appendChild(toast);
    setTimeout(() => { toast.style.opacity = '0'; }, 4000);
    setTimeout(() => { toast.remove(); }, 4700);
};

// 翌日以降に isFullyBooked を自動リセット（起動時に呼び出す）
const resetExpiredFullyBooked = async () => {
    const todayStr = getTodayString();
    let casts = await storageGet('LINE_CASTS', []);
    let changed = false;
    for (const c of casts) {
        if (c.isFullyBooked && c.isFullyBookedDate !== todayStr) {
            c.isFullyBooked = false;
            c.isFullyBookedDate = null;
            changed = true;
        }
    }
    if (changed) {
        await storageSet('LINE_CASTS', casts);
        console.log('🔄 isFullyBooked を翌日にリセットしました');
    }
};

// コース時間の警告文を計算（null = 問題なし）
// nomType: "" / "N" / "P"
const calcDurationWarning = (shiftEndMs, startTimeMs, durationMins, nomType = '') => {
    const warnings = [];
    if (nomType === 'P' && durationMins > 60) {
        warnings.push('⚠️ 初指名は最大60分までです');
    }
    if (shiftEndMs && startTimeMs && durationMins > 0) {
        if (startTimeMs >= shiftEndMs) {
            warnings.push('⚠️ 退勤時間を過ぎているためご案内できません');
        } else {
            const endTimeMs = startTimeMs + durationMins * 60000;
            if (endTimeMs > shiftEndMs) {
                const maxMins = Math.ceil((shiftEndMs - startTimeMs) / (30 * 60000)) * 30;
                warnings.push(`⚠️ 退勤時間を超えています。【${maxMins}分】コースまでならご案内可能です。`);
            }
        }
    }
    return warnings.length > 0 ? warnings.join(' / ') : null;
};

const saveReservationFromHistory = async (customerName, customerId, chatHistory, fromSync = false, _caller = '?', syncHref = null) => {
    // ① インスタンスチェック
    if (!_instanceActive) return;
    // dedup チェック（fromSync=true のときはスキップ）
    if (!fromSync) {
        const now = Date.now();
        const dedupKey = `LINE_SAVE_DEDUP_${customerId}`;
        const last = parseInt(sessionStorage.getItem(dedupKey) || '0', 10);
        if (now - last < 5000) return;
        sessionStorage.setItem(dedupKey, String(now));
    }
    // ■月日 ブロックが存在しない場合は処理しない（顧客メッセージのみのチャットを誤検知しない）
    if (!chatHistory.match(/■[\s　]*\d+[\s　]*月[\s　]*\d+[\s　]*日/)) {
        return;
    }

    const blocks = chatHistory.split(/(?=■[\s　]*\d+[\s　]*月[\s　]*\d+[\s　]*日)/);

    if (blocks.length > 0) {
        const lastBlock = blocks[blocks.length - 1];
        // strictMode=true: ■なし行を補完しない・Geminiフォールバックも使わない
        // → 顧客メッセージの内容を誤って予約として保存するのを防ぐ
        // チャット固有URLを取得（同名顧客を正確に区別するため）
        // チャット行の<a>要素はドロップダウン用(#chatlist-menu-dropdown)で固有URLを持たないため、
        // window.location.href（チャット表示中のページURL）を使用する
        let _chatHref = syncHref || window.location.href;
        const res = parseReservationText(lastBlock, customerName, customerId, true, _chatHref);
        console.log('📋 [自動保存] strictMode解析結果', { customerName, chatHref: _chatHref, res: res ? `${res.castName} ${new Date(res.startTime).toLocaleString('ja-JP')}` : 'null（保存なし）' });

        // キャンセル文脈チェック: 当欠・女の子お休み等の店側キャンセル通知があれば保存しない
        // 「女の子の都合により、お休み」（定型文の免責事項）との誤検知を避けるため
        // 「女の子が〜お休みとなって」のように「が」+「となって」で限定する
        const _CANCEL_CTX_PATTERNS = [
            /当欠/,
            /女の子が.*お休みとなって/,
            /ご案内が出来なくなってしまいました/,
            /ご案内できなくなってしまいました/,
            /お休みとなってしまいご案内/,
        ];
        if (res && _CANCEL_CTX_PATTERNS.some(p => p.test(lastBlock))) {
            console.log(`🚫 [自動保存] キャンセル文脈を検出したため保存をスキップ: ${customerName}`);
            return;
        }

        const nowMs = Date.now();
        const maxFutureMs = nowMs + 45 * 24 * 60 * 60000; // 45日超は過去チャット由来とみなす
        const graceMs = fromSync ? 72 * 3600000 : 3600000; // 同期時は72h前まで、通常は1h前まで
        if (res && res.endTime > nowMs - graceMs && res.startTime < maxFutureMs) {
            // キャスト名バリデーション: LINE_CASTS に登録がある場合はキャスト一覧と照合
            const allCastsForWarn = await storageGet('LINE_CASTS', []);
            if (allCastsForWarn.length > 0) {
                const { noStr: resNoStr, name: resName } = parseCastName(res.castName);
                const matchedCast = allCastsForWarn.find(c => {
                    if (resNoStr) return parseInt(c.no, 10) === parseInt(resNoStr, 10);
                    const fullName = (c.lastName || '') + (c.firstName || '');
                    return c.lastName === resName || fullName === resName;
                });
                if (!matchedCast) {
                    console.warn(`🚫 キャスト名が一致しないため自動保存をスキップ: "${res.castName}"`);
                    return;
                }
            }

            let saved = await storageGet('LINE_RESERVATIONS', []);
            const existingRes = saved.find(r => r.id === res.id && r.duration === res.duration && r.nomType === res.nomType);
            const isAlreadySaved = !!existingRes;
            if (!isAlreadySaved) console.log(`💾 [自動保存] 新規保存: ${customerName}`);

            // chatHref が空 or 変わっている場合は更新（同期による誤href修正のため）
            if (isAlreadySaved && res.chatHref && existingRes.chatHref !== res.chatHref) {
                existingRes.chatHref = res.chatHref;
                await storageSet('LINE_RESERVATIONS', saved);
                console.log(`🔗 [自動保存] chatHref更新: ${customerName} → ${res.chatHref}`);
            }

            if (!isAlreadySaved) {
                await saveReservationToStorage(res);
                showReservationToast(res);
                // シフト超過チェック（警告のみ。保存はブロックしない）
                const { noStr: resNoStr, name: resName } = parseCastName(res.castName);
                const resCastDb = allCastsForWarn.find(c => {
                    if (resNoStr) return parseInt(c.no, 10) === parseInt(resNoStr, 10);
                    return c.lastName === resName || (c.lastName + c.firstName) === resName;
                });
                if (resCastDb?.shiftEnd) {
                    const shiftWarn = calcDurationWarning(resCastDb.shiftEnd, res.startTime, res.duration, res.nomType);
                    if (shiftWarn) showShiftWarningToast(res.castName, shiftWarn);
                }
            }
        }
    }
};

const processConfirmIntent = async (customerId, customerName, targetCastName = null) => {
    let saved = await storageGet('LINE_RESERVATIONS', []);
    const now = Date.now();

    // 対象顧客の未来の未確認予約を抽出
    const candidates = saved.filter(r => {
        const customerMatch = (customerId && r.customerId === customerId) ||
                              (!customerId && r.customerName === customerName) ||
                              (!r.customerId && r.customerName === customerName);
        return customerMatch && r.endTime > now && !r.isConfirmed;
    });

    if (candidates.length === 0) return;

    let target = null;

    // 【優先】targetCastName が指定されていればキャスト名で絞り込み
    if (targetCastName && targetCastName !== 'NONE') {
        const normalizedTarget = targetCastName.replace(/No\.\d+\s*/g, '').trim();
        if (normalizedTarget) {
            const castMatches = candidates.filter(r =>
                r.castName && r.castName.includes(normalizedTarget)
            );
            if (castMatches.length > 0) {
                target = castMatches.sort((a, b) => a.startTime - b.startTime)[0];
            }
        }
    }

    // 【フォールバック】startTime が最も近い未来の未確認予約を1件だけ更新
    if (!target) {
        target = candidates.sort((a, b) => a.startTime - b.startTime)[0];
    }

    if (target) {
        target.isConfirmed = true;
        await storageSet('LINE_RESERVATIONS', saved);
    }
};

/**
 * 早めご案内判定: キャストが「早めご案内」対象かどうかを判定する
 * 対象条件（いずれかを満たす場合 true）:
 *   1. 次の案内可能時間が現在時刻から45分以内
 *   2. 予約なし + 出勤時間内
 * @param {object} castDb - LINE_CASTS のキャストオブジェクト
 * @param {Array} castReservations - このキャストの当日予約一覧（ソート済み）
 * @param {number} nowTime - 現在時刻（Date.now()）
 * @returns {{ isTarget: boolean, reason: string }}
 */
const isEarlyGuidanceTarget = (castDb, castReservations, nowTime) => {
    if (!castDb) return { isTarget: false, reason: '' };

    const shiftStart = castDb.shiftStart;
    const shiftEnd = castDb.shiftEnd;

    // シフト未設定 → 判定スキップ
    if (!shiftStart || !shiftEnd) return { isTarget: false, reason: 'shift_unknown' };

    // シフトが当日のデータか確認（日付が違えばスキップ）
    if (new Date(shiftStart).toDateString() !== new Date().toDateString()) return { isTarget: false, reason: 'shift_not_today' };

    // 出勤前 or 退勤後 → 対象外
    if (nowTime < shiftStart || nowTime > shiftEnd) return { isTarget: false, reason: 'off_hours' };

    // 未来の予約を抽出
    const futureRes = castReservations.filter(r => r.endTime >= nowTime);

    // 条件2: 予約なし + 出勤中 → 即案内可能
    if (futureRes.length === 0) {
        return { isTarget: true, reason: 'no_reservations' };
    }

    // 条件1: 次の案内可能時間が45分以内か判定
    const gaps = findAvailableGaps(futureRes, nowTime);
    if (gaps.length > 0) {
        const earliestIdx = findEarliestGapIndex(gaps);
        if (earliestIdx >= 0) {
            const gap = gaps[earliestIdx];
            const waitMinutes = Math.floor((gap.effectiveStartMs - nowTime) / 60000);
            if (waitMinutes <= 45) {
                return { isTarget: true, reason: 'within_45min' };
            }
        }
    }

    return { isTarget: false, reason: 'too_far' };
};

// ==========================================
// 【2.5】待機時間（インターバル）管理
// ==========================================

const getTodayString = () => {
    const d = new Date();
    return `${d.getFullYear()}-${d.getMonth()+1}-${d.getDate()}`;
};

const getCastInterval = async (castName) => {
    let intervalsObj = await storageGet('LINE_CAST_INTERVALS');
    if (!intervalsObj || typeof intervalsObj !== 'object' || !intervalsObj.data) {
        intervalsObj = { date: "", data: {} };
    }
    if (intervalsObj.date !== getTodayString()) {
        return 0;
    }
    return intervalsObj.data[castName] || 0;
};

const updateCastInterval = async (castName, changeMins, reset = false) => {
    let intervalsObj = await storageGet('LINE_CAST_INTERVALS');
    const today = getTodayString();

    if (!intervalsObj || typeof intervalsObj !== 'object' || intervalsObj.date !== today || !intervalsObj.data) {
        intervalsObj = { date: today, data: {} };
    }

    let current = intervalsObj.data[castName] || 0;
    if (reset) {
        current = 0;
    } else {
        current += changeMins;
        if (current < 0) current = 0;
    }

    intervalsObj.data[castName] = current;
    await storageSet('LINE_CAST_INTERVALS', intervalsObj);
};

// ==========================================
// 【3】カスタムUI処理 (モーダル・設定パネル)
// ==========================================

const navigateToChat = (customerName, customerId = null, chatHref = null) => {
    const searchName = customerName.replace(/(さん|様)$/, '').replace(/[\s　]/g, '').trim();
    const searchId = customerId ? customerId.replace(/[\s　]/g, '').trim() : null;
    console.log(`[遷移機能] 検索: name="${searchName}" id="${searchId}" chatUrl="${chatHref}"`);

    // モーダル・パネルを閉じる
    const modal = document.querySelector('.res-modal-overlay');
    if (modal) modal.remove();
    const schedulePanel = document.getElementById('target-cast-schedule-panel');
    if (schedulePanel) schedulePanel.classList.remove('show');

    // 既に対象のチャットを表示中ならスキップ
    if (chatHref && chatHref === window.location.href) {
        console.log(`[遷移機能] 既に対象のチャットを表示中`);
        return;
    }

    // 【優先】DOM内でチャット行を検索（スムーズスクロール遷移）
    const chatRows = document.querySelectorAll('.list-group-item-chat, .list-group-item-action');
    let targetRow = null;
    let targetNameEl = null;

    for (let row of chatRows) {
        const nameEl = row.querySelector('.font-weight-bold, h5, .text-truncate, .chat-list-name');
        if (!nameEl) continue;
        const rowText = nameEl.textContent.replace(/[\s　]/g, '');

        // 【優先】customerId で完全一致（例: "トシ(28)" === "トシ(28)"）
        if (searchId && searchId !== searchName && rowText === searchId) {
            targetRow = row;
            targetNameEl = nameEl;
            break;
        }

        // 完全一致 or 前方一致のみ（部分一致 .includes() を廃止してミスヒット防止）
        if (!targetRow && (rowText === searchName || rowText.startsWith(searchName + '(') || rowText.startsWith(searchName + '（'))) {
            targetRow = row;
            targetNameEl = nameEl;
            // break しない: searchId による完全一致が後続行で見つかる可能性を残す
        }
    }

    if (targetRow && targetNameEl) {
        console.log(`[遷移機能] DOM内で対象を発見。スムーズスクロールで遷移します。`);
        targetRow.scrollIntoView({ behavior: 'smooth', block: 'center' });
        setTimeout(() => {
            const clickTarget = targetRow.tagName.toLowerCase() === 'a' ? targetRow : (targetRow.querySelector('a') || targetRow);
            targetNameEl.click();
            if (clickTarget !== targetNameEl) clickTarget.click();
        }, 300);
        return;
    }

    // 【フォールバック】DOM内に見つからない場合、chatHrefがあればURL遷移
    if (chatHref && chatHref.startsWith('http')) {
        console.log(`[遷移機能] DOM内に見つからず。URL直接遷移: ${chatHref}`);
        window.location.href = chatHref;
        return;
    }

    alert(`${customerName} 様のチャットが見つかりませんでした。\n（左側のリストをスクロールして読み込ませてみてください）`);
};

const showCustomConfirm = (title, message, onYes, yesLabel = 'そのまま入力する') => {
    const overlay = document.createElement('div');
    overlay.className = 'my-custom-overlay';
    overlay.innerHTML = `
        <div class="my-custom-modal">
            <h3 style="color:#dc2626;">${title}</h3>
            <p>${message}</p>
            <div class="my-modal-btns">
                <button type="button" class="my-btn-cancel" id="cc-cancel">キャンセル</button>
                <button type="button" class="my-btn-danger" id="cc-yes">${yesLabel}</button>
            </div>
        </div>
    `;
    document.body.appendChild(overlay);

    overlay.onclick = (e) => {
        if (e.target.closest('#cc-cancel') || e.target === overlay) {
            overlay.remove();
        } else if (e.target.closest('#cc-yes')) {
            overlay.remove();
            onYes();
        }
    };
};

const showCastManagerModal = () => {
    const existing = document.querySelector('.cast-modal-overlay');
    if (existing) existing.remove();

    const overlay = document.createElement('div');
    overlay.className = 'my-custom-overlay cast-modal-overlay';

    const renderContent = async () => {
        let casts = await storageGet('LINE_CASTS', []);

        let rows = casts.map(c => `
            <tr>
                <td>${c.no}</td>
                <td>${c.lastName}</td>
                <td><input type="text" class="cast-edit-first" data-no="${c.no}" value="${c.firstName || ''}" style="width:80px; padding:2px; border:1px solid #d1d5db; border-radius:2px;" placeholder="名前"></td>
                <td><button type="button" class="res-delete-btn" data-no="${c.no}">削除</button></td>
            </tr>
        `).join('');
        if (rows === '') rows = `<tr><td colspan="4" style="text-align:center;color:#9ca3af;">キャストが登録されていません</td></tr>`;

        overlay.innerHTML = `
            <div class="my-custom-modal cast-manager-modal">
                <h3 style="display:flex;align-items:center;gap:6px;margin-top:0;">
                    <span style="flex:1;">👩 キャスト名簿の管理</span>
                    <button type="button" id="cast-close" title="閉じる" style="flex-shrink:0;width:28px;height:28px;border-radius:6px;border:none;background:#ef4444;color:white;font-size:15px;font-weight:bold;cursor:pointer;line-height:1;display:flex;align-items:center;justify-content:center;transition:all 0.2s;">✕</button>
                </h3>
                <div style="display: flex; gap: 16px;">
                    <div style="flex: 1.2;">
                        <div style="max-height:250px; overflow-y:auto;">
                            <table class="res-table" id="cast-table">
                                <thead><tr><th>No</th><th>苗字</th><th>名前(下)</th><th>操作</th></tr></thead>
                                <tbody>${rows}</tbody>
                            </table>
                        </div>
                        <h4 style="font-size:13px; margin: 16px 0 8px 0; color:#4b5563;">➕ 手動で追加</h4>
                        <div class="res-form" style="grid-template-columns: 1fr 2fr 2fr;">
                            <input type="text" id="cast-no" placeholder="No.">
                            <input type="text" id="cast-last" placeholder="苗字">
                            <input type="text" id="cast-first" placeholder="名前 (判明時)">
                        </div>
                        <button type="button" class="my-btn-cancel" style="background:#10b981; color:white; width:100%;" id="cast-add">一覧に追加</button>
                    </div>
                    <div style="flex: 1; border-left: 1px solid #e5e7eb; padding-left: 16px;">
                        <h4 style="font-size:13px; margin-top:0; color:#4b5563;">🌐 自動抽出 (URL または テキスト)</h4>
                        <p style="font-size:11px; color:#6b7280; margin-bottom:8px;">キャスト一覧ページのURL、またはサイトの文字を全コピーして貼り付けてください。</p>
                        <textarea id="cast-import-text" style="width:100%; height:160px; padding:8px; border:1px solid #d1d5db; border-radius:4px; font-size:12px; resize:none;" placeholder="https://... または サイトのテキストをペースト"></textarea>
                        <button type="button" class="my-btn-cancel" style="background:#3b82f6; color:white; width:100%; margin-top:8px;" id="cast-import-btn">抽出して追加</button>
                        <div id="cast-import-status" style="font-size:11px; margin-top:8px; color:#059669; text-align:center;"></div>
                    </div>
                </div>
            </div>
        `;
    };

    overlay.onclick = async (e) => {
        const target = e.target;

        if (e.target.closest('#cast-close') || target === overlay) {
            overlay.remove();
        }
        else if (target.id === 'cast-add') {
            let no = overlay.querySelector('#cast-no').value.trim();
            const last = overlay.querySelector('#cast-last').value.trim();
            const first = overlay.querySelector('#cast-first').value.trim();
            if(!no || !last) return alert('Noと苗字を入力してください');

            const numMatch = no.match(/\d+/);
            if (!numMatch) return alert('Noには数字を含めてください');
            no = parseInt(numMatch[0], 10).toString();

            let currentCasts = await storageGet('LINE_CASTS', []);
            if(!currentCasts.find(c => c.no === no && c.lastName === last)) {
                currentCasts.push({no, lastName: last, firstName: first});
                await storageSet('LINE_CASTS', currentCasts);
            }
            renderContent();
        }
        else if (target.classList.contains('res-delete-btn')) {
            const no = target.getAttribute('data-no');
            let casts = await storageGet('LINE_CASTS', []);
            const newData = casts.filter(r => r.no !== no);
            await storageSet('LINE_CASTS', newData);
            renderContent();
        }
        else if (target.id === 'cast-import-btn') {
            const text = overlay.querySelector('#cast-import-text').value.trim();
            if(!text) return;

            let contentToParse = text;
            const statusEl = overlay.querySelector('#cast-import-status');
            statusEl.style.color = '#3b82f6'; statusEl.textContent = '処理中...';

            if (text.startsWith('http://') || text.startsWith('https://')) {
                try {
                    const res = await fetch(text);
                    if (!res.ok) throw new Error('通信エラー');
                    contentToParse = await res.text();
                } catch (err) {
                    statusEl.style.color = '#ef4444';
                    statusEl.textContent = '取得失敗: セキュリティによりブロック。テキストを直接ペーストしてください。';
                    return;
                }
            }

            const cleanText = contentToParse.replace(/<[^>]+>/g, ' ');
            const regex = /(?:No\.?|ナンバー)?\s*(\d{1,4})[\s　:：]+([一-龯ぁ-んァ-ヶ]{1,5})/ig;
            let match; let count = 0;
            let currentCasts = await storageGet('LINE_CASTS', []);

            while ((match = regex.exec(cleanText)) !== null) {
                const numMatch = match[1].match(/\d+/);
                if (!numMatch) continue;

                let no = parseInt(numMatch[0], 10).toString();
                let lastName = match[2];

                if(!currentCasts.find(c => c.no === no && c.lastName === lastName)){
                    currentCasts.push({no, lastName, firstName: ""});
                    count++;
                }
            }
            await storageSet('LINE_CASTS', currentCasts);

            statusEl.style.color = '#10b981';
            statusEl.textContent = `${count}名のキャストを抽出しました！`;
            if(count > 0) renderContent();
        }
    };

    overlay.onchange = async (e) => {
        if (e.target.classList.contains('cast-edit-first')) {
            const no = e.target.getAttribute('data-no');
            const val = e.target.value.trim();
            let currentCasts = await storageGet('LINE_CASTS', []);
            let targetC = currentCasts.find(c => c.no === no);
            if(targetC) targetC.firstName = val;
            await storageSet('LINE_CASTS', currentCasts);
        }
    };

    document.body.appendChild(overlay);
    renderContent();
};

const showReservationsModal = () => {
    const existing = document.querySelector('.res-modal-overlay');
    if(existing) existing.remove();

    const overlay = document.createElement('div');
    overlay.className = 'my-custom-overlay res-modal-overlay';

    const renderContent = async () => {
        // 再描画前のスクロール位置を保存
        const savedScroll = overlay.querySelector('.res-scroll-area')?.scrollTop ?? 0;
        overlay.__renderContent = renderContent; // 同期後の再描画用に参照を保存
        try {
            const currentContext = getChatHistoryContext();
            const currentCustName = currentContext.customerName || '';
            const currentCustId   = currentContext.customerId   || '';

            const [saved, casts, _modalIntervalsObj] = await Promise.all([
                storageGet('LINE_RESERVATIONS', []),
                storageGet('LINE_CASTS', []),
                storageGet('LINE_CAST_INTERVALS')
            ]);
            const _modalTodayStr = getTodayString();
            const _getIntervalLocal = (castName) => {
                if (!_modalIntervalsObj || typeof _modalIntervalsObj !== 'object' || !_modalIntervalsObj.data || _modalIntervalsObj.date !== _modalTodayStr) return 0;
                return _modalIntervalsObj.data[castName] || 0;
            };
            const now = new Date();
            const nowTime = now.getTime();

            let formattedSaved = saved.filter(r => {
                const startOfToday = new Date(now.getFullYear(), now.getMonth(), now.getDate(), 0, 0, 0).getTime();
                return r.endTime > startOfToday;
            }).map(r => {
                const castInfoObj = parseCastName(r.castName);
                let sortNo = 9999;
                let sortName = castInfoObj.name;
                let displayCastName = r.castName;

                if (castInfoObj.noStr) {
                    sortNo = parseInt(castInfoObj.noStr, 10);
                    const dbCast = casts.find(c => parseInt(c.no, 10) === sortNo);
                    if (dbCast) {
                        sortName = dbCast.lastName;
                        displayCastName = `No.${sortNo} ${dbCast.lastName}${dbCast.firstName}`;
                    } else {
                        displayCastName = `No.${sortNo} ${castInfoObj.name}`;
                    }
                } else {
                    const dbCast = casts.find(c => c.lastName === castInfoObj.name || (c.lastName + c.firstName) === castInfoObj.name);
                    if (dbCast) {
                        sortNo = parseInt(dbCast.no, 10) || 9999;
                        sortName = dbCast.lastName;
                        displayCastName = `No.${dbCast.no} ${dbCast.lastName}${dbCast.firstName || ''}`;
                    }
                }
                return { ...r, displayCastName, sortNo, sortName };
            });

            const todayStart = new Date(now.getFullYear(), now.getMonth(), now.getDate()).getTime();
            const tomorrowStart = todayStart + 86400000;
            const dayNames = ['日','月','火','水','木','金','土'];

            // 今日・明日は予約がなくても常に表示
            const todayDate = new Date(todayStart);
            const tomorrowDate = new Date(tomorrowStart);
            const grouped = {
                today: {
                    label: `📌 本日 ${todayDate.getMonth()+1}/${todayDate.getDate()}(${dayNames[todayDate.getDay()]})`,
                    order: todayStart,
                    dateStr: `${todayDate.getMonth()+1}/${todayDate.getDate()}`,
                    casts: {}
                },
                tomorrow: {
                    label: `🚀 明日 ${tomorrowDate.getMonth()+1}/${tomorrowDate.getDate()}(${dayNames[tomorrowDate.getDay()]})`,
                    order: tomorrowStart,
                    dateStr: `${tomorrowDate.getMonth()+1}/${tomorrowDate.getDate()}`,
                    casts: {}
                }
            };

            formattedSaved.forEach(r => {
                const rDate = new Date(r.startTime);
                const rDayStart = new Date(rDate.getFullYear(), rDate.getMonth(), rDate.getDate()).getTime();

                let dayKey, dayLabel;
                if (rDayStart === todayStart) {
                    dayKey = 'today';
                    dayLabel = `📌 本日 ${rDate.getMonth()+1}/${rDate.getDate()}(${dayNames[rDate.getDay()]})`;
                } else if (rDayStart === tomorrowStart) {
                    dayKey = 'tomorrow';
                    dayLabel = `🚀 明日 ${rDate.getMonth()+1}/${rDate.getDate()}(${dayNames[rDate.getDay()]})`;
                } else {
                    dayKey = `day_${rDayStart}`;
                    dayLabel = `📅 ${rDate.getMonth()+1}/${rDate.getDate()}(${dayNames[rDate.getDay()]})`;
                }

                if (!grouped[dayKey]) {
                    grouped[dayKey] = {
                        label: dayLabel,
                        order: rDayStart,
                        dateStr: `${rDate.getMonth()+1}/${rDate.getDate()}`,
                        casts: {}
                    };
                }

                const castKey = r.sortNo + '_' + r.sortName;
                if (!grouped[dayKey].casts[castKey]) {
                    grouped[dayKey].casts[castKey] = {
                        displayCastName: r.displayCastName,
                        sortNo: r.sortNo,
                        sortName: r.sortName,
                        reservations: []
                    };
                }
                grouped[dayKey].casts[castKey].reservations.push(r);
            });

            let html = '';
            const sortedDays = Object.values(grouped).sort((a, b) => a.order - b.order);

            {
                for (const day of sortedDays) {
                    const dayType = day.order === todayStart ? 'today' : day.order === tomorrowStart ? 'tomorrow' : 'other';
                    const safeDateStr = (day.dateStr || '').replace(/"/g, '&quot;');
                    const safeCustName = currentCustName.replace(/"/g, '&quot;');
                    html += `<div class="res-day-group" data-day="${dayType}">
                        <div class="res-day-header">${day.label}<button class="day-add-btn" data-date="${safeDateStr}" type="button">＋</button></div>
                        <div class="day-inline-form">
                            <div class="dif-row">
                                <input class="dif-date" value="${safeDateStr} " placeholder="月/日 時:分" style="width:120px;">
                                <input class="dif-cast" placeholder="No.〇〇 キャスト名" style="flex:1; min-width:110px;">
                                <input class="dif-cust" value="${safeCustName}" placeholder="お客様名" style="flex:1; min-width:80px;">
                                <input class="dif-dur" type="number" placeholder="分" style="width:60px;">
                                <select class="dif-nom" style="width:70px;">
                                    <option value="">指名なし</option>
                                    <option value="N">本(N)</option>
                                    <option value="P">初(P)</option>
                                </select>
                                <button class="dif-submit" type="button">追加</button>
                                <button class="dif-cancel" type="button">×</button>
                            </div>
                            <div class="dur-warn dif-dur-warn"></div>
                        </div>`;

                    const sortedCasts = Object.values(day.casts).sort((a, b) => {
                        if (a.sortNo !== b.sortNo) return a.sortNo - b.sortNo;
                        return a.sortName.localeCompare(b.sortName);
                    });

                    html += `<div class="res-cast-grid">`;
                    const isToday    = (day.order === todayStart);
                    const isTomorrow = (day.order === tomorrowStart);
                    for (const cast of sortedCasts) {
                        const safeCastName = cast.displayCastName.replace(/"/g, '&quot;');
                        const safeCustForCast = currentCustName.replace(/"/g, '&quot;');

                        // キャストDBデータ（シフト・満了情報）を取得
                        const dbCast = casts.find(c => parseInt(c.no, 10) === cast.sortNo);
                        const castNo = dbCast?.no || '';
                        const isFullyBooked = !!(dbCast?.isFullyBooked);
                        // 時間外判定: 本日ブロックかつシフト終了時刻を過ぎている場合
                        const isOffHours = isToday && !isFullyBooked && dbCast?.shiftEnd
                            && (new Date(dbCast.shiftEnd).toDateString() === new Date(todayStart).toDateString())
                            && Date.now() > dbCast.shiftEnd;
                        const fbClass = isFullyBooked ? 'is-full' : (isOffHours ? 'is-off-hours' : 'is-available');
                        const fbText  = isFullyBooked ? '満了' : (isOffHours ? '時間外' : '受付中');

                        // シフト入力UI（本日：編集可、明日：参照のみ）
                        let shiftHtml = '';
                        if (isToday && castNo) {
                            const shiftStartMs = dbCast?.shiftStart || null;
                            const shiftEndMs   = dbCast?.shiftEnd   || null;
                            const today0 = new Date(todayStart);
                            const isShiftToday = shiftStartMs && (new Date(shiftStartMs).toDateString() === today0.toDateString());
                            if (isShiftToday && shiftEndMs) {
                                shiftHtml = `<div class="shift-input-row">
                                    <span>🕐</span>
                                    <input type="time" step="1800" class="shift-start-input" value="${toTimeInputValue(shiftStartMs)}" data-cast-no="${castNo}">
                                    <span>〜</span>
                                    <input type="time" step="1800" class="shift-end-input" value="${toTimeInputValue(shiftEndMs)}" data-cast-no="${castNo}">
                                    <button class="shift-save-btn" data-cast-no="${castNo}" type="button">保存</button>
                                </div>`;
                            } else {
                                shiftHtml = `<div class="shift-input-row">
                                    <span class="shift-unregistered-badge">⚠️ 未登録</span>
                                    <input type="time" step="1800" class="shift-start-input" placeholder="--:--" data-cast-no="${castNo}">
                                    <span>〜</span>
                                    <input type="time" step="1800" class="shift-end-input" placeholder="--:--" data-cast-no="${castNo}">
                                    <button class="shift-save-btn" data-cast-no="${castNo}" type="button">保存</button>
                                </div>`;
                            }
                        } else if (isTomorrow) {
                            // 明日のシフト表示（ポータル同期値を参照のみで表示）
                            const tShiftStartMs = dbCast?.tomorrowShiftStart || null;
                            const tShiftEndMs   = dbCast?.tomorrowShiftEnd   || null;
                            const tomorrow0 = new Date(tomorrowStart);
                            const isShiftTomorrow = tShiftStartMs && (new Date(tShiftStartMs).toDateString() === tomorrow0.toDateString());
                            if (isShiftTomorrow && tShiftEndMs) {
                                shiftHtml = `<div class="shift-input-row">
                                    <span>🕐</span>
                                    <span class="shift-time-label">${toTimeInputValue(tShiftStartMs)}〜${toTimeInputValue(tShiftEndMs)}</span>
                                </div>`;
                            } else {
                                shiftHtml = `<div class="shift-input-row">
                                    <span class="shift-unregistered-badge">📡 未取得</span>
                                </div>`;
                            }
                        }

                        html += `<div class="res-cast-block">
                            <div class="res-cast-header">
                                <span>👩 ${cast.displayCastName}</span>
                                <button type="button" class="fully-booked-toggle ${fbClass} cast-booked-toggle" data-cast-no="${castNo}" data-is-booked="${isFullyBooked}">${fbText}</button>
                                <button class="cast-add-btn" type="button" data-date="${safeDateStr}" data-cast="${safeCastName}">＋</button>
                            </div>
                            ${shiftHtml}
                            <div class="cast-inline-form">
                                <div class="cif-row">
                                    <input class="cif-date" value="${safeDateStr} " placeholder="月/日 時:分" style="width:120px;">
                                    <input class="cif-cast" value="${safeCastName}" placeholder="キャスト名" style="flex:1; min-width:100px;">
                                    <input class="cif-cust" value="${safeCustForCast}" placeholder="お客様名" style="flex:1; min-width:80px;">
                                    <input class="cif-dur" type="number" placeholder="分" style="width:60px;">
                                    <select class="cif-nom" style="width:70px;">
                                        <option value="">指名なし</option>
                                        <option value="N">本(N)</option>
                                        <option value="P">初(P)</option>
                                    </select>
                                    <button class="cif-submit" type="button">追加</button>
                                    <button class="cif-cancel" type="button">×</button>
                                </div>
                                <div class="dur-warn cif-dur-warn"></div>
                            </div>
                            <div class="res-cards">`;

                        let prevEndTime = null;

                        // ダブルブッキング検出（同キャスト内で時間が重複している予約を特定）
                        const sortedCastRes = cast.reservations.sort((a, b) => a.startTime - b.startTime);
                        const doubleIdxSet = new Set();
                        for (let _i = 0; _i < sortedCastRes.length - 1; _i++) {
                            for (let _j = _i + 1; _j < sortedCastRes.length; _j++) {
                                if (sortedCastRes[_j].startTime < sortedCastRes[_i].endTime) {
                                    doubleIdxSet.add(_i);
                                    doubleIdxSet.add(_j);
                                } else break;
                            }
                        }

                        sortedCastRes.forEach((r, rIdx) => {
                            const sTime = r.startTime;
                            const eTime = r.endTime;
                            const isDouble = doubleIdxSet.has(rIdx);

                            html += generateGapIndicatorHTML(prevEndTime, sTime);
                            prevEndTime = eTime;

                            const tStr = formatTimeRange(sTime, eTime);

                            let durClass = '';
                            let nomText = '';
                            if (r.nomType === 'P') { durClass = 'nom-p'; nomText = '初指名'; }
                            else if (r.nomType === 'N') { durClass = 'nom-n'; nomText = '本指名'; }
                            let durationNomText = nomText ? `${r.duration}分 ${nomText}` : `${r.duration}分`;

                            const { cardClass, statusHtml } = getReservationStatusInfo(r, nowTime);
                            const safeCustomerName = r.customerName ? r.customerName.replace(/"/g, '&quot;') : '';
                            const safeCustomerIdModal = r.customerId ? r.customerId.replace(/"/g, '&quot;') : safeCustomerName;
                            const safeChatHrefModal = (r.chatHref || '').replace(/"/g, '&quot;');
                            const doubleBadge = isDouble ? `<div><span class="res-double-badge">⚠️ 被り注意</span></div>` : '';
                            const walkinBadge = r.isWalkin ? `<span style="display:inline-block; background:#f5f3ff; color:#7c3aed; border:1px solid #c4b5fd; border-radius:8px; padding:1px 6px; font-size:10px; font-weight:600; margin-left:6px;">📋来店${r.amount ? ' ¥' + r.amount.toLocaleString() : ''}${r.discount ? ' ' + r.discount : ''}</span>` : '';
                            const isModalCurCust = (currentCustId && r.customerId === currentCustId) || (!currentCustId && currentCustName && r.customerName === currentCustName);
                            const modalCurCustStyle = isModalCurCust ? ' outline: 2px solid #3b82f6; background: #eff6ff;' : '';

                            html += `
                                <div class="res-card ${cardClass}${isDouble ? ' is-double' : ''}" data-customer="${safeCustomerName}" data-customer-id="${safeCustomerIdModal}" data-chat-href="${safeChatHrefModal}" title="クリックで ${safeCustomerName} 様のチャットへ遷移" style="${modalCurCustStyle}">
                                    <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:6px; padding-right:22px;">
                                        <div style="font-size:13px; font-weight:700; color:#374151; letter-spacing:-0.5px;">${tStr}${walkinBadge}</div>
                                        <div style="user-select:none;">${statusHtml}</div>
                                    </div>
                                    ${doubleBadge}
                                    <div style="display:flex; justify-content:space-between; align-items:center;">
                                        <div class="res-card-cust" title="${r.customerName} 様">${r.customerName} 様${isModalCurCust ? ' <span style="color:#2563eb; font-size:10px; font-weight:bold;">(この方)</span>' : ''}</div>
                                        <div style="display:flex; align-items:center; gap:6px; flex-shrink:0;">
                                            <span class="res-card-dur ${durClass}">${durationNomText}</span>
                                        </div>
                                    </div>
                                    <button type="button" class="res-card-del res-delete-btn" data-id="${r.id}" data-customer="${safeCustomerName}" data-time="${tStr}">×</button>
                                </div>
                            `;
                        });

                        html += `</div>`;

                        const futureRes = cast.reservations.filter(r => r.endTime >= nowTime);
                        if (futureRes.length > 0 && !isFullyBooked) {
                            const lastRes = futureRes[futureRes.length - 1];
                            const intervalMins = _getIntervalLocal(cast.displayCastName);
                            const nextAvailableMs = lastRes.endTime + (intervalMins * 60000);
                            const freeTimeStr = formatTime(nextAvailableMs);

                            html += generateIntervalBadgeHTML(intervalMins);
                            html += generateIntervalControlsHTML(cast.displayCastName, freeTimeStr);
                        }
                        html += `</div>`;
                    }
                    html += `</div></div>`;
                }
            }

            overlay.innerHTML = `
                <div class="my-custom-modal res-manager-modal">
                    <h3 style="display:flex;align-items:center;gap:6px;margin:0 0 8px 0;">
                        <span style="flex:1;">📅 現在の予約状況</span>
                        <button id="modal-shift-sync-btn" title="ポータルからシフトを同期" style="flex-shrink:0;width:30px;height:30px;border-radius:50%;border:1px solid #d1d5db;background:#f9fafb;color:#374151;font-size:13px;cursor:pointer;display:flex;align-items:center;justify-content:center;transition:all 0.2s;">📡</button>
                        <button id="modal-sync-btn" title="予約データを同期" style="flex-shrink:0;width:30px;height:30px;border-radius:50%;border:1px solid #d1d5db;background:#f9fafb;color:#374151;font-size:13px;cursor:pointer;display:flex;align-items:center;justify-content:center;transition:all 0.2s;">🔄</button>
                        <div style="width:12px;"></div>
                        <button type="button" id="res-close" title="閉じる" style="flex-shrink:0;width:28px;height:28px;border-radius:6px;border:none;background:#ef4444;color:white;font-size:15px;font-weight:bold;cursor:pointer;line-height:1;display:flex;align-items:center;justify-content:center;transition:all 0.2s;">✕</button>
                    </h3>
                    <div class="res-scroll-area" style="flex: 1; overflow-y: auto; padding-right: 8px; margin-bottom: 20px; min-height: 0;">
                        ${html}
                    </div>
                    <h4 style="font-size:13px; margin: 0 0 8px 0; color:#4b5563;">➕ 手動で予約を追加</h4>
                    <div class="res-form">
                        <div style="display:flex; gap:4px;">
                            <input type="date" id="man-date-d" style="flex:1; border:1px solid #d1d5db; padding:6px; border-radius:4px; font-size:12px; box-sizing:border-box;">
                            <input type="time" id="man-date-t" step="1800" style="width:100px; border:1px solid #d1d5db; padding:6px; border-radius:4px; font-size:12px; box-sizing:border-box;">
                        </div>
                        <input type="text" id="man-cast" placeholder="No.〇〇 キャスト名 (さん不要)">
                        <input type="text" id="man-cust" placeholder="お客様名">
                        <div style="display: flex; gap: 4px;">
                            <input type="number" id="man-dur" placeholder="時間(分)" style="width: 60%;">
                            <select id="man-nom" style="border: 1px solid #d1d5db; padding: 6px; border-radius: 4px; font-size: 12px; width: 40%; box-sizing: border-box; background: white;">
                                <option value="">指名なし</option>
                                <option value="N">本(N)</option>
                                <option value="P">初(P)</option>
                            </select>
                        </div>
                    </div>
                    <div class="dur-warn" id="man-dur-warn" style="margin: -4px 0 8px 0;"></div>
                    <div class="my-modal-btns">
                        <button type="button" class="my-btn-cancel" style="background:#10b981; color:white;" id="res-add">追加</button>
                    </div>
                </div>
            `;

            // スクロール位置を復元
            const scrollArea = overlay.querySelector('.res-scroll-area');
            if (scrollArea && savedScroll > 0) scrollArea.scrollTop = savedScroll;

            // 日付フィールドに今日の日付を自動入力
            const todayStr = `${now.getFullYear()}-${String(now.getMonth()+1).padStart(2,'0')}-${String(now.getDate()).padStart(2,'0')}`;
            const dateInput = overlay.querySelector('#man-date-d');
            if (dateInput) dateInput.value = todayStr;

            // 現在のチャット相手の名前を顧客名フィールドに自動入力
            if (currentCustName) {
                const custInput = overlay.querySelector('#man-cust');
                if (custInput) custInput.value = currentCustName;
            }
        } catch (error) {
            console.error("予約一覧の生成中にエラーが発生しました:", error);
            overlay.innerHTML = `
                <div class="my-custom-modal res-manager-modal">
                    <h3 style="display:flex;align-items:center;gap:6px;margin-top:0;">
                        <span style="flex:1;">⚠️ 読み込みエラー</span>
                        <button type="button" id="res-close" title="閉じる" style="flex-shrink:0;width:28px;height:28px;border-radius:6px;border:none;background:#ef4444;color:white;font-size:15px;font-weight:bold;cursor:pointer;line-height:1;display:flex;align-items:center;justify-content:center;">✕</button>
                    </h3>
                    <p>データの読み込み中にエラーが発生しました。時間を置いて再度お試しください。</p>
                    <p style="font-size:11px; color:#ef4444;">${error.message}</p>
                </div>
            `;
        }
    };

    // 手動追加フォームの共通処理（#res-add とインラインフォームで共用）
    const handleAddReservation = async (dStr, castVal, cust, dur, nom) => {
        if (!dStr || !castVal || !cust || !dur) return alert('全ての項目を入力してください');
        const match = dStr.match(/(\d+)\/(\d+)\s+(\d+):(\d+)/);
        if (!match) return alert('日時は 「月/日 時:分」 の形式で入力してください');
        const { cleanName } = parseCastName(castVal);
        const now = new Date();
        const startTime = parseDateFromContext(now.getFullYear(), now.getMonth() + 1, parseInt(match[1],10), parseInt(match[2],10), parseInt(match[3],10), parseInt(match[4],10));
        const newRes = {
            id: cust + "_" + startTime + "_" + Date.now(),
            customerId: cust, customerName: cust,
            castName: cleanName, nomType: nom,
            startTime, endTime: startTime + dur * 60000, duration: dur, isConfirmed: false
        };
        const conflict = await checkDoubleBooking(newRes);
        if (conflict) {
            let msg = conflict.type === 'cast'
                ? `【警告】${conflict.conflictRes.castName}さんは ${formatTime(conflict.conflictRes.startTime)}から予約が入っています。追加しますか？`
                : `【警告】${conflict.conflictRes.customerName}様は同時間帯に ${conflict.conflictRes.castName}さんの予約が入っています。追加しますか？`;
            if (!confirm(msg)) return;
        }
        await saveReservationToStorage(newRes);
        renderContent();
    };

    // ===== リアルタイムコース警告（oninput）=====
    overlay.addEventListener('input', async (e) => {
        let durEl = null, warnEl = null, dateInput = null, castInput = null, nomInput = null;

        if (e.target.id === 'man-dur') {
            durEl     = e.target;
            warnEl    = overlay.querySelector('#man-dur-warn');
            // 日付・時刻を別フィールドから結合して仮想 dateInput として扱う
            const manDateD = overlay.querySelector('#man-date-d')?.value || '';
            const manDateT = overlay.querySelector('#man-date-t')?.value || '';
            if (manDateD && manDateT) {
                const [, mm, dd] = manDateD.split('-');
                dateInput = { value: `${parseInt(mm,10)}/${parseInt(dd,10)} ${manDateT}` };
            }
            castInput = overlay.querySelector('#man-cast');
            nomInput  = overlay.querySelector('#man-nom');
        } else if (e.target.classList.contains('cif-dur')) {
            durEl     = e.target;
            warnEl    = durEl.closest('.cast-inline-form')?.querySelector('.cif-dur-warn');
            dateInput = durEl.closest('.cast-inline-form')?.querySelector('.cif-date');
            castInput = durEl.closest('.cast-inline-form')?.querySelector('.cif-cast');
            nomInput  = durEl.closest('.cast-inline-form')?.querySelector('.cif-nom');
        } else if (e.target.classList.contains('dif-dur')) {
            durEl     = e.target;
            warnEl    = durEl.closest('.day-inline-form')?.querySelector('.dif-dur-warn');
            dateInput = durEl.closest('.day-inline-form')?.querySelector('.dif-date');
            castInput = durEl.closest('.day-inline-form')?.querySelector('.dif-cast');
            nomInput  = durEl.closest('.day-inline-form')?.querySelector('.dif-nom');
        }

        if (!durEl || !warnEl) return;

        const durVal = parseInt(durEl.value, 10);
        const nomVal = nomInput?.value || '';

        if (!durVal || isNaN(durVal)) {
            warnEl.textContent = ''; warnEl.style.display = 'none'; return;
        }

        // キャストのシフト終了時刻を取得
        let shiftEndMs = null, startTimeMs = null;
        const allCastsW = await storageGet('LINE_CASTS', []);
        if (castInput?.value) {
            const { noStr: wNoStr, name: wName } = parseCastName(castInput.value.trim());
            const wDbC = allCastsW.find(c => wNoStr ? parseInt(c.no,10) === parseInt(wNoStr,10) : (c.lastName === wName || (c.lastName + c.firstName) === wName));
            shiftEndMs = wDbC?.shiftEnd || null;
        }
        if (dateInput?.value) {
            const m = dateInput.value.trim().match(/(\d+)\/(\d+)\s+(\d+):(\d+)/);
            if (m) {
                const now = new Date();
                startTimeMs = parseDateFromContext(now.getFullYear(), now.getMonth() + 1, parseInt(m[1],10), parseInt(m[2],10), parseInt(m[3],10), parseInt(m[4],10));
            }
        }

        const warn = calcDurationWarning(shiftEndMs, startTimeMs, durVal, nomVal);
        if (warn) { warnEl.textContent = warn; warnEl.style.display = 'block'; }
        else       { warnEl.textContent = ''; warnEl.style.display = 'none'; }
    });

    overlay.onclick = async (e) => {
        const delBtn = e.target.closest('.res-delete-btn');
        const toggleBtn = e.target.closest('.modal-status-toggle');
        const intBtn = e.target.closest('.interval-btn');
        const card = e.target.closest('.res-card');

        // 同期ボタン（API同期優先、失敗時はDOM同期にフォールバック）
        if (e.target.closest('#modal-sync-btn')) {
            e.stopPropagation();
            overlay.remove();
            if (_apiSync.botId) {
                runApiSync('full');
            } else {
                runChatSync();
            }
            return;
        }

        // 📡 シフト同期ボタン（ポータルサイトから取得）
        if (e.target.closest('#modal-shift-sync-btn')) {
            e.stopPropagation();
            const btn = e.target.closest('#modal-shift-sync-btn');
            btn.textContent = '⏳';
            btn.disabled = true;
            syncPortalShifts().then((result) => {
                btn.textContent = '📡';
                btn.disabled = false;
                const { ok, updatedCount, tomorrowCount, tomorrowError } = result;
                if (ok) {
                    showShiftSyncToast(updatedCount, tomorrowCount, tomorrowError);
                    renderContent(); // シフト情報を再描画
                    debouncedUpdateTargetCastScheduleUI(); // パネル側も連動更新
                } else {
                    alert('ポータルサイトへの接続に失敗しました。\nbackground.js が読み込まれているか確認してください。');
                }
            });
            return;
        }

        // シフト時間の保存
        if (e.target.closest('.shift-save-btn')) {
            e.stopPropagation();
            const btn = e.target.closest('.shift-save-btn');
            const castNo = btn.getAttribute('data-cast-no');
            const block = btn.closest('.res-cast-block') || btn.parentElement;
            const startInput = block?.querySelector('.shift-start-input');
            const endInput   = block?.querySelector('.shift-end-input');
            if (!startInput?.value || !endInput?.value) { alert('シフト開始・終了時間を入力してください'); return; }
            const [sh, sm] = startInput.value.split(':').map(Number);
            const [eh, em] = endInput.value.split(':').map(Number);
            const today = new Date();
            const startMs = new Date(today.getFullYear(), today.getMonth(), today.getDate(), sh, sm, 0, 0).getTime();
            const endDate = new Date(today.getFullYear(), today.getMonth(), today.getDate(), eh, em, 0, 0);
            // 深夜またぎ対応
            if (eh < sh || (eh === sh && em < sm)) endDate.setDate(endDate.getDate() + 1);
            const endMs = endDate.getTime();
            let allCasts = await storageGet('LINE_CASTS', []);
            const targetC = allCasts.find(c => c.no === castNo);
            if (targetC) {
                targetC.shiftStart = startMs;
                targetC.shiftEnd   = endMs;
                await storageSet('LINE_CASTS', allCasts);
                renderContent();
                debouncedUpdateTargetCastScheduleUI(); // パネル側も連動更新
            }
            return;
        }

        // 満了トグル（モーダル内キャストヘッダー）
        if (e.target.closest('.cast-booked-toggle')) {
            e.stopPropagation();
            const btn = e.target.closest('.cast-booked-toggle');
            const castNo  = btn.getAttribute('data-cast-no');
            const isBooked = btn.getAttribute('data-is-booked') === 'true';
            let allCasts = await storageGet('LINE_CASTS', []);
            const targetC = allCasts.find(c => c.no === castNo);
            if (targetC) {
                targetC.isFullyBooked     = !isBooked;
                targetC.isFullyBookedDate = !isBooked ? getTodayString() : null;
                await storageSet('LINE_CASTS', allCasts);
                renderContent();
                debouncedUpdateTargetCastScheduleUI();
            }
            return;
        }

        // 日付ヘッダーの「＋」ボタン → インラインフォームの表示切り替え
        if (e.target.closest('.day-add-btn')) {
            e.stopPropagation();
            const group = e.target.closest('.res-day-group');
            const form = group?.querySelector('.day-inline-form');
            if (form) form.style.display = getComputedStyle(form).display === 'none' ? 'block' : 'none';
            return;
        }

        // 日付インラインフォームの「×」
        if (e.target.closest('.dif-cancel')) {
            e.stopPropagation();
            const form = e.target.closest('.day-inline-form');
            if (form) form.style.display = 'none';
            return;
        }

        // 日付インラインフォームの「追加」
        if (e.target.closest('.dif-submit')) {
            e.stopPropagation();
            const form = e.target.closest('.day-inline-form');
            const dStr  = form.querySelector('.dif-date').value.trim();
            const cast  = form.querySelector('.dif-cast').value.trim();
            const cust  = form.querySelector('.dif-cust').value.trim();
            const dur   = parseInt(form.querySelector('.dif-dur').value, 10);
            const nom   = form.querySelector('.dif-nom').value;
            await handleAddReservation(dStr, cast, cust, dur, nom);
            return;
        }

        // キャストヘッダーの「＋」ボタン → インラインフォームの表示切り替え
        if (e.target.closest('.cast-add-btn')) {
            e.stopPropagation();
            const block = e.target.closest('.res-cast-block');
            const form = block?.querySelector('.cast-inline-form');
            if (form) form.style.display = getComputedStyle(form).display === 'none' ? 'block' : 'none';
            return;
        }

        // キャストインラインフォームの「×」
        if (e.target.closest('.cif-cancel')) {
            e.stopPropagation();
            const form = e.target.closest('.cast-inline-form');
            if (form) form.style.display = 'none';
            return;
        }

        // キャストインラインフォームの「追加」
        if (e.target.closest('.cif-submit')) {
            e.stopPropagation();
            const form = e.target.closest('.cast-inline-form');
            const dStr  = form.querySelector('.cif-date').value.trim();
            const cast  = form.querySelector('.cif-cast').value.trim();
            const cust  = form.querySelector('.cif-cust').value.trim();
            const dur   = parseInt(form.querySelector('.cif-dur').value, 10);
            const nom   = form.querySelector('.cif-nom').value;
            await handleAddReservation(dStr, cast, cust, dur, nom);
            return;
        }

        if (e.target.closest('#res-close') || e.target === overlay) {
            overlay.remove();
        }
        else if (e.target.closest('#res-add')) {
            const dateVal = overlay.querySelector('#man-date-d')?.value || '';
            const timeVal = overlay.querySelector('#man-date-t')?.value || '';
            // "YYYY-MM-DD" → "M/D" に変換し、時刻と結合して "M/D H:MM" 形式にする
            let dStr = '';
            if (dateVal && timeVal) {
                const [, mm, dd] = dateVal.split('-');
                dStr = `${parseInt(mm,10)}/${parseInt(dd,10)} ${timeVal}`;
            }
            const cast = overlay.querySelector('#man-cast').value.trim();
            const cust = overlay.querySelector('#man-cust').value.trim();
            const dur  = parseInt(overlay.querySelector('#man-dur').value, 10);
            const nom  = overlay.querySelector('#man-nom').value;
            await handleAddReservation(dStr, cast, cust, dur, nom);
        }
        else if (delBtn) {
            e.stopPropagation();
            const id = delBtn.getAttribute('data-id');
            const delCustomer = delBtn.getAttribute('data-customer') || '';
            const delTime = delBtn.getAttribute('data-time') || '';
            const confirmMsg = delCustomer && delTime
                ? `${delCustomer} 様 / ${delTime} の予約を削除しますか？`
                : 'この予約を削除しますか？';
            if (!confirm(confirmMsg)) return;
            let saved = await storageGet('LINE_RESERVATIONS', []);
            const deletedRes = saved.find(r => r.id === id);
            saved = saved.filter(r => r.id !== id);
            await storageSet('LINE_RESERVATIONS', saved);
            // 満了自動解除: 削除した予約のキャストが満了中なら受付中に戻す
            if (deletedRes?.castName) {
                let allCasts = await storageGet('LINE_CASTS', []);
                const { noStr: delNoStr, name: delName } = parseCastName(deletedRes.castName);
                const delCast = allCasts.find(c => delNoStr ? parseInt(c.no,10) === parseInt(delNoStr,10) : (c.lastName === delName || (c.lastName + c.firstName) === delName));
                if (delCast?.isFullyBooked) {
                    delCast.isFullyBooked     = false;
                    delCast.isFullyBookedDate = null;
                    await storageSet('LINE_CASTS', allCasts);
                    showStatusRevertToast(deletedRes.castName);
                    debouncedUpdateTargetCastScheduleUI();
                }
            }
            renderContent();
        }
        else if (toggleBtn) {
            e.stopPropagation();
            const id = toggleBtn.getAttribute('data-id');
            const currentStatus = toggleBtn.getAttribute('data-confirmed') === 'true';
            let saved = await storageGet('LINE_RESERVATIONS', []);
            let target = saved.find(r => r.id === id);
            if (target) {
                target.isConfirmed = !currentStatus;
                await storageSet('LINE_RESERVATIONS', saved);
                renderContent();
                debouncedUpdateTargetCastScheduleUI();
            }
        }
        else if (intBtn) {
            e.stopPropagation();
            const castName = intBtn.getAttribute('data-cast');
            if (intBtn.classList.contains('add')) {
                await updateCastInterval(castName, 5);
            } else if (intBtn.classList.contains('sub')) {
                await updateCastInterval(castName, -5);
            } else if (intBtn.classList.contains('reset')) {
                await updateCastInterval(castName, 0, true);
            }
            renderContent();
            debouncedUpdateTargetCastScheduleUI();
        }
        else if (card) {
            const customerName = card.getAttribute('data-customer');
            const customerId   = card.getAttribute('data-customer-id');
            const chatHref     = card.getAttribute('data-chat-href') || null;
            if (customerName) {
                navigateToChat(customerName, customerId, chatHref);
            }
        }
    };

    document.body.appendChild(overlay);
    renderContent();
};

// ========== 代済み（来店）入力モーダル ==========
const showWalkinModal = async () => {
    const existing = document.querySelector('.walkin-overlay');
    if (existing) existing.remove();

    const casts = await storageGet('LINE_CASTS', []);
    const todayDateStr = new Date().toDateString();
    const castSorter = (a, b) => (parseInt(a.no, 10) || 9999) - (parseInt(b.no, 10) || 9999);
    // 出勤中キャストを優先表示（shiftStart の日付が本日 = 出勤）、各グループ内はNo.順
    const onShiftCasts = casts.filter(c => c.shiftStart && new Date(c.shiftStart).toDateString() === todayDateStr).sort(castSorter);
    const offShiftCasts = casts.filter(c => !(c.shiftStart && new Date(c.shiftStart).toDateString() === todayDateStr)).sort(castSorter);
    const sortedCasts = [...onShiftCasts, ...offShiftCasts];

    // 現在時刻をデフォルト値に
    const now = new Date();
    const defaultTime = `${String(now.getHours()).padStart(2,'0')}:${String(now.getMinutes()).padStart(2,'0')}`;

    const overlay = document.createElement('div');
    overlay.className = 'walkin-overlay';
    overlay.innerHTML = `
        <div class="walkin-modal">
            <div class="walkin-header">
                <h3>📋 代済み（来店）入力</h3>
                <button type="button" class="walkin-close" title="閉じる">✕</button>
            </div>
            <div class="walkin-tabs">
                <button type="button" class="walkin-tab active" data-tab="form">📝 フォーム入力</button>
                <button type="button" class="walkin-tab" data-tab="ai">🤖 AIテキスト入力</button>
            </div>
            <div class="walkin-body">
                <!-- Mode B: AIテキスト入力エリア（上部・非表示デフォルト） -->
                <div id="walkin-ai-panel" style="display:none;">
                    <div class="walkin-ai-area">
                        <label style="display:block; font-size:12px; font-weight:600; color:#374151; margin-bottom:4px;">伝票テキストを貼り付け</label>
                        <textarea id="walkin-ai-text" class="walkin-field" placeholder="例: No.3 みく 90分 本指名 15000円 N2割引 20:00〜"></textarea>
                    </div>
                    <button type="button" class="walkin-ai-btn" id="walkin-ai-parse">🤖 AIで解析して自動入力</button>
                    <div class="walkin-ai-result" id="walkin-ai-result"></div>
                    <div class="walkin-ai-error" id="walkin-ai-error"></div>
                </div>

                <!-- Mode A: フォーム入力フィールド -->
                <div id="walkin-form-panel">
                    <div class="walkin-field">
                        <label>キャスト名</label>
                        ${casts.length > 0 ? `
                        <select id="walkin-cast">
                            <option value="">-- 選択 --</option>
                            ${onShiftCasts.length > 0 ? '<optgroup label="🟢 本日出勤">' : ''}
                            ${onShiftCasts.map(c => `<option value="No.${c.no} ${c.lastName}${c.firstName || ''}">No.${c.no} ${c.lastName}${c.firstName || ''}</option>`).join('')}
                            ${onShiftCasts.length > 0 ? '</optgroup>' : ''}
                            ${offShiftCasts.length > 0 ? '<optgroup label="⚪ その他">' : ''}
                            ${offShiftCasts.map(c => `<option value="No.${c.no} ${c.lastName}${c.firstName || ''}">No.${c.no} ${c.lastName}${c.firstName || ''}</option>`).join('')}
                            ${offShiftCasts.length > 0 ? '</optgroup>' : ''}
                        </select>` : `
                        <input type="text" id="walkin-cast" class="walkin-field" placeholder="例: No.3 みく" style="font-size:13px; padding:8px;">
                        <div style="font-size:10px; color:#9ca3af; margin-top:2px;">⚠️ キャスト未登録です。設定パネルからポータル連携してください。</div>`}
                    </div>
                    <div class="walkin-row2">
                        <div class="walkin-field">
                            <label>コース時間</label>
                            <select id="walkin-duration">
                                <option value="60">60分</option>
                                <option value="90" selected>90分</option>
                                <option value="120">120分</option>
                            </select>
                        </div>
                        <div class="walkin-field">
                            <label>予約時間</label>
                            <input type="time" id="walkin-time" value="${defaultTime}">
                        </div>
                    </div>
                    <div class="walkin-field">
                        <label>指名区分</label>
                        <div class="walkin-nom-btns">
                            <button type="button" class="walkin-nom-btn" data-nom="N">N<br><span style="font-size:10px;font-weight:400;">本指名</span></button>
                            <button type="button" class="walkin-nom-btn" data-nom="P">P<br><span style="font-size:10px;font-weight:400;">初指名</span></button>
                            <button type="button" class="walkin-nom-btn" data-nom="F">F<br><span style="font-size:10px;font-weight:400;">フリー</span></button>
                        </div>
                    </div>
                    <div class="walkin-row2">
                        <div class="walkin-field">
                            <label>金額（税込）</label>
                            <input type="number" id="walkin-amount" placeholder="15000" step="1000" min="0">
                        </div>
                        <div class="walkin-field">
                            <label>割引区分</label>
                            <select id="walkin-discount">
                                <option value="">割引なし</option>
                                <option value="R1">R1</option>
                                <option value="N2">N2</option>
                                <option value="F1">F1</option>
                                <option value="F1.5">F1.5</option>
                            </select>
                        </div>
                    </div>
                </div>

                <button type="button" class="walkin-submit" id="walkin-save">💾 予約として保存</button>
            </div>
        </div>
    `;

    // --- イベントハンドリング ---
    let selectedNom = '';

    overlay.onclick = async (e) => {
        // 閉じるボタン or オーバーレイクリック
        if (e.target.closest('.walkin-close') || e.target === overlay) {
            overlay.remove();
            return;
        }

        // タブ切り替え
        const tabBtn = e.target.closest('.walkin-tab');
        if (tabBtn) {
            const tabName = tabBtn.getAttribute('data-tab');
            overlay.querySelectorAll('.walkin-tab').forEach(t => t.classList.remove('active'));
            tabBtn.classList.add('active');
            const formPanel = overlay.querySelector('#walkin-form-panel');
            const aiPanel = overlay.querySelector('#walkin-ai-panel');
            if (tabName === 'ai') {
                aiPanel.style.display = 'block';
                formPanel.style.display = 'none';
                // テキストが入力済みなら「再解析」ラベルに切り替え
                const aiText = overlay.querySelector('#walkin-ai-text');
                const parseBtn = overlay.querySelector('#walkin-ai-parse');
                if (aiText?.value?.trim() && parseBtn && !parseBtn.disabled) {
                    parseBtn.textContent = '🔄 AIで再解析';
                }
            } else {
                aiPanel.style.display = 'none';
                formPanel.style.display = 'block';
            }
            // AI解析後にフォームに戻る場合、フォームも保存ボタンも常に表示
            overlay.querySelector('#walkin-save').style.display = tabName === 'ai' ? 'none' : 'block';
            return;
        }

        // 指名区分ボタン
        const nomBtn = e.target.closest('.walkin-nom-btn');
        if (nomBtn) {
            const nom = nomBtn.getAttribute('data-nom');
            // 同じボタンを再クリックで解除
            if (selectedNom === nom) {
                selectedNom = '';
                overlay.querySelectorAll('.walkin-nom-btn').forEach(b => b.className = 'walkin-nom-btn');
            } else {
                selectedNom = nom;
                overlay.querySelectorAll('.walkin-nom-btn').forEach(b => b.className = 'walkin-nom-btn');
                nomBtn.classList.add(`selected-${nom}`);
            }
            return;
        }

        // AI解析ボタン
        if (e.target.closest('#walkin-ai-parse')) {
            const textArea = overlay.querySelector('#walkin-ai-text');
            const rawText = textArea?.value?.trim();
            if (!rawText) return alert('テキストを入力してください');

            const parseBtn = overlay.querySelector('#walkin-ai-parse');
            const resultDiv = overlay.querySelector('#walkin-ai-result');
            const errorDiv = overlay.querySelector('#walkin-ai-error');
            resultDiv.style.display = 'none';
            errorDiv.style.display = 'none';
            parseBtn.disabled = true;
            parseBtn.textContent = '🔄 解析中...';

            try {
                const apiKey = await storageGet('ANTHROPIC_API_KEY');
                if (!apiKey) {
                    errorDiv.textContent = '⚠️ Anthropic APIキーが設定されていません。設定パネルから入力してください。';
                    errorDiv.style.display = 'block';
                    return;
                }

                const response = await new Promise((resolve, reject) => {
                    chrome.runtime.sendMessage({
                        type: 'FETCH_ANTHROPIC_API',
                        apiKey: apiKey,
                        body: {
                            model: 'claude-sonnet-4-20250514',
                            max_tokens: 300,
                            messages: [{
                                role: 'user',
                                content: `以下は来店伝票テキストです。予約情報を抽出してJSON形式で返してください。

テキスト:
${rawText}

以下のJSON形式のみで回答してください（余計な説明不要）:
{
  "castName": "キャスト名（No.付きならNo.含む）",
  "duration": 数値（分）,
  "nomType": "N"または"P"または"F"または"",
  "amount": 数値または null,
  "discount": "割引区分文字列"または"",
  "time": "HH:MM"
}

判定ルール:
- 本指名→N, 初指名→P, フリー→F
- 不明な項目はnullまたは空文字`
                            }]
                        }
                    }, (res) => {
                        if (chrome.runtime.lastError) reject(new Error(chrome.runtime.lastError.message));
                        else resolve(res);
                    });
                });

                if (!response?.ok) {
                    throw new Error(response?.error || 'API呼び出しに失敗しました');
                }

                const aiText = response.data?.content?.[0]?.text || '';
                const jsonMatch = aiText.match(/\{[\s\S]*\}/);
                if (!jsonMatch) throw new Error('AIの応答からJSONを抽出できませんでした');

                const parsed = JSON.parse(jsonMatch[0]);
                resultDiv.innerHTML = `✅ 解析完了: <strong>${parsed.castName || '?'}</strong> / ${parsed.duration || '?'}分 / ${parsed.nomType || '?'} / ¥${parsed.amount || '?'} / ${parsed.discount || 'なし'} / ${parsed.time || '?'}`;
                resultDiv.style.display = 'block';

                // フォームに自動入力
                if (parsed.castName) {
                    const castSelect = overlay.querySelector('#walkin-cast');
                    const { cleanName, noStr } = parseCastName(parsed.castName);
                    // ドロップダウンからマッチするものを選択
                    let matched = false;
                    for (let opt of castSelect.options) {
                        if (!opt.value) continue;
                        const optInfo = parseCastName(opt.value);
                        if (noStr && optInfo.noStr && optInfo.noStr === noStr) { opt.selected = true; matched = true; break; }
                        if (optInfo.name === cleanName || opt.value.includes(cleanName)) { opt.selected = true; matched = true; break; }
                    }
                    if (!matched && parsed.castName) {
                        // マッチしなかった場合、新しいoptionを追加
                        const newOpt = document.createElement('option');
                        newOpt.value = parsed.castName;
                        newOpt.textContent = parsed.castName + ' (AI)';
                        newOpt.selected = true;
                        castSelect.appendChild(newOpt);
                    }
                }
                if (parsed.duration) overlay.querySelector('#walkin-duration').value = String(parsed.duration);
                if (parsed.time) overlay.querySelector('#walkin-time').value = parsed.time;
                if (parsed.amount) overlay.querySelector('#walkin-amount').value = String(parsed.amount);
                if (parsed.discount) overlay.querySelector('#walkin-discount').value = parsed.discount;
                if (parsed.nomType) {
                    selectedNom = parsed.nomType;
                    overlay.querySelectorAll('.walkin-nom-btn').forEach(b => {
                        b.className = 'walkin-nom-btn';
                        if (b.getAttribute('data-nom') === parsed.nomType) b.classList.add(`selected-${parsed.nomType}`);
                    });
                }

                // フォームタブに切り替えて確認させる
                overlay.querySelectorAll('.walkin-tab').forEach(t => t.classList.remove('active'));
                overlay.querySelector('.walkin-tab[data-tab="form"]').classList.add('active');
                // AIタブに「解析済み」表示を追加（再度クリックで再解析可能であることを示す）
                const aiTabBtn = overlay.querySelector('.walkin-tab[data-tab="ai"]');
                if (aiTabBtn && !aiTabBtn.textContent.includes('✅')) aiTabBtn.textContent = '🤖 AIテキスト入力 ✅';
                overlay.querySelector('#walkin-ai-panel').style.display = 'none';
                overlay.querySelector('#walkin-form-panel').style.display = 'block';
                overlay.querySelector('#walkin-save').style.display = 'block';

            } catch (err) {
                console.error('[代済み入力] AI解析エラー:', err);
                errorDiv.textContent = `❌ エラー: ${err.message}`;
                errorDiv.style.display = 'block';
            } finally {
                parseBtn.disabled = false;
                parseBtn.textContent = '🤖 AIで解析して自動入力';
            }
            return;
        }

        // 保存ボタン
        if (e.target.closest('#walkin-save')) {
            const castVal = overlay.querySelector('#walkin-cast').value;
            const duration = parseInt(overlay.querySelector('#walkin-duration').value, 10);
            const timeVal = overlay.querySelector('#walkin-time').value;
            const amount = overlay.querySelector('#walkin-amount').value ? parseInt(overlay.querySelector('#walkin-amount').value, 10) : null;
            const discount = overlay.querySelector('#walkin-discount').value;

            if (!castVal) return alert('キャストを選択してください');
            if (!timeVal) return alert('予約時間を入力してください');

            const { cleanName } = parseCastName(castVal);
            const now2 = new Date();
            const [h, m] = timeVal.split(':').map(Number);
            const startTime = parseDateFromContext(now2.getFullYear(), now2.getMonth() + 1, now2.getMonth() + 1, now2.getDate(), h, m);
            const endTime = startTime + duration * 60000;

            const customerContext = getChatHistoryContext();
            const customerName = customerContext.customerName || '来店客';
            const customerId = customerContext.customerId || customerName;

            const newRes = {
                id: customerId + '_walkin_' + startTime + '_' + Date.now(),
                customerId: customerId,
                customerName: customerName,
                castName: cleanName,
                nomType: selectedNom,
                startTime: startTime,
                endTime: endTime,
                duration: duration,
                isConfirmed: true, // 来店済みなので確定扱い
                isWalkin: true,    // 代済みフラグ
                amount: amount,
                discount: discount,
                chatHref: window.location.href || ''
            };

            // ダブルブッキングチェック
            const conflict = await checkDoubleBooking(newRes);
            if (conflict) {
                const msg = conflict.type === 'cast'
                    ? `【警告】${conflict.conflictRes.castName}さんは ${formatTime(conflict.conflictRes.startTime)}から予約があります。それでも保存しますか？`
                    : `【警告】${conflict.conflictRes.customerName}様は同時間帯に別の予約があります。それでも保存しますか？`;
                if (!confirm(msg)) return;
            }

            await saveReservationToStorage(newRes);
            showReservationToast(newRes);
            debouncedUpdateTargetCastScheduleUI();
            // 予約一覧モーダルが開いていれば再描画
            const resModal = document.querySelector('.res-modal-overlay');
            if (resModal?.__renderContent) resModal.__renderContent();

            overlay.remove();
            return;
        }
    };

    document.body.appendChild(overlay);
};

// APIキー未設定バナーの表示・非表示
const showApiKeyMissingBanner = () => {
    if (document.querySelector('.api-key-banner')) return;
    const banner = document.createElement('div');
    banner.className = 'api-key-banner';
    banner.innerHTML = `
        <span>⚠️ AI機能を使うにはGemini APIキーの設定が必要です</span>
        <button type="button" id="banner-open-settings">設定を開く</button>
        <button type="button" class="banner-close">×</button>
    `;
    document.body.appendChild(banner);
    banner.querySelector('#banner-open-settings').addEventListener('click', (e) => {
        e.stopPropagation();
        const panel = document.getElementById('gemini-config-panel');
        if (panel && panel.classList.contains('collapsed')) panel.classList.remove('collapsed');
    });
    banner.querySelector('.banner-close').addEventListener('click', (e) => {
        e.stopPropagation();
        banner.remove();
    });
};
const dismissApiKeyBanner = () => {
    const banner = document.querySelector('.api-key-banner');
    if (banner) banner.remove();
};

const createConfigPanel = async () => {
    if (document.getElementById('gemini-config-panel')) return;
    const panel = document.createElement('div');
    panel.id = 'gemini-config-panel';
    panel.className = 'collapsed';
    panel.title = "拡張設定";

    // ポータル設定の現在状態を取得
    const config = await storageGet('LINE_CONFIG', {});
    const portalConfigured = !!config.portalPostParams;
    const portalStatusHtml = portalConfigured
        ? `<div class="portal-status" style="background:#ecfdf5;color:#065f46;">✅ ${config.portalShopName || '設定済み'}</div>`
        : `<div class="portal-status" style="background:#fef2f2;color:#991b1b;">⚠️ 未設定（デフォルト値で動作中）</div>`;

    panel.innerHTML = `
        <div class="config-title" id="panel-header">
            <span class="title-text">⚙️ 拡張設定</span>
            <span class="toggle-icon">⚙️</span>
        </div>
        <div class="config-content">
            <div class="config-section-label">💎 AI設定</div>
            <div style="font-size:11px; color:#6b7280; margin-bottom:4px;">1. APIキーを入力:</div>
            <input type="password" id="gemini-api-key" class="config-input" placeholder="AIza...から始まるキー">
            <button type="button" id="search-models-btn" class="config-btn" style="width:100%; margin-bottom:12px; background:#3b82f6;">🔍 使えるモデルを自動検索</button>
            <div style="font-size:11px; color:#6b7280; margin-bottom:4px;">2. 診断されたモデルから選択:</div>
            <select id="gemini-model" class="config-input" style="cursor: pointer;"><option value="">↑先に検索ボタンを押してください</option></select>
            <div style="display:flex; gap:8px;"><button type="button" id="save-gemini-key" class="config-btn" style="width:100%; background:#10b981;">✅ 保存 ＆ 接続テスト</button></div>
            <div id="gemini-test-status" class="config-status"></div>

            <div class="config-section-label">🏪 ポータル連携</div>
            <div id="portal-current-status">${portalStatusHtml}</div>
            <div style="font-size:11px; color:#6b7280; margin-bottom:4px;">駅チカの店舗ページURLを入力:</div>
            <input type="url" id="portal-shop-url" class="config-input" placeholder="https://ranking-deli.jp/fuzoku/.../shop/XXXXX/" value="${config.portalShopUrl || ''}">
            <button type="button" id="portal-validate-btn" class="config-btn" style="width:100%; background:#7c3aed;">🔍 検証 & 保存</button>
            <div id="portal-test-status" class="config-status"></div>

            <div class="config-section-label">🤖 Anthropic API（代済み入力AI）</div>
            <div style="font-size:11px; color:#6b7280; margin-bottom:4px;">代済み入力のAI解析に使用するAPIキー:</div>
            <input type="password" id="anthropic-api-key" class="config-input" placeholder="sk-ant-...から始まるキー">
            <button type="button" id="save-anthropic-key" class="config-btn" style="width:100%; background:#7c3aed;">💾 保存</button>
            <div id="anthropic-test-status" class="config-status"></div>

            <div class="config-section-label">🎨 アカウント背景色</div>
            <div style="font-size:11px; color:#6b7280; margin-bottom:6px;">
                このアカウント: <strong id="account-color-name">---</strong>
            </div>
            <div class="account-color-picker" id="account-color-picker"></div>
        </div>
    `;

    document.body.appendChild(panel);

    const keyInput = document.getElementById('gemini-api-key');
    const modelSelect = document.getElementById('gemini-model');

    const [savedKey, savedModel] = await Promise.all([storageGet('GEMINI_API_KEY'), storageGet('GEMINI_MODEL')]);
    if (savedKey) keyInput.value = savedKey;
    if (savedModel) modelSelect.innerHTML = `<option value="${savedModel}">${savedModel}</option>`;

    const toggleIcon = panel.querySelector('.toggle-icon');
    const toggle = () => {
        panel.classList.toggle('collapsed');
        toggleIcon.textContent = panel.classList.contains('collapsed') ? '⚙️' : '✕';
    };
    document.getElementById('panel-header').addEventListener('click', (e) => { e.stopPropagation(); toggle(); });
    panel.addEventListener('click', (e) => { if (panel.classList.contains('collapsed')) toggle(); });

    const showConfigStatus = (msg, bg, color) => {
        const el = document.getElementById('gemini-test-status');
        el.innerText = msg; el.style.display = 'block'; el.style.backgroundColor = bg; el.style.color = color;
        setTimeout(() => { if(el) el.style.display = 'none'; }, 4000);
    };

    const showPortalStatus = (msg, bg, color) => {
        const el = document.getElementById('portal-test-status');
        el.innerText = msg; el.style.display = 'block'; el.style.backgroundColor = bg; el.style.color = color;
        setTimeout(() => { if(el) el.style.display = 'none'; }, 5000);
    };

    document.getElementById('search-models-btn').addEventListener('click', async (e) => {
        e.stopPropagation();
        const searchBtn = e.target;
        const key = keyInput.value.trim();
        if (!key) return showConfigStatus('❌ キーが空です', '#fef2f2', '#991b1b');

        searchBtn.disabled = true; searchBtn.textContent = "⏳ 検索中...";
        showConfigStatus('⏳ Googleに問い合わせ中...', '#fffbeb', '#92400e');

        try {
            const res = await fetch(`https://generativelanguage.googleapis.com/v1beta/models?key=${key}`);
            const data = await res.json();
            if (!res.ok) {
                alert(`【APIキーエラー】\n${data.error?.message || '不明なエラー'}`);
                showConfigStatus('❌ 検索失敗', '#fef2f2', '#991b1b');
                return;
            }
            const validModels = (data.models || []).filter(m => m.supportedGenerationMethods?.includes('generateContent') && m.name.includes('gemini')).map(m => m.name.replace('models/', ''));
            if (validModels.length === 0) {
                alert("【エラー】\nGeminiモデルが見つかりませんでした。"); showConfigStatus('❌ モデルなし', '#fef2f2', '#991b1b');
            } else {
                const available = validModels.filter(m => !m.includes('vision') || m.includes('flash'));
                modelSelect.innerHTML = available.map(m => `<option value="${m}">${m}</option>`).join('');
                modelSelect.value = available.find(m => m === 'gemini-1.5-flash') || available[0];
                showConfigStatus(`✨ ${validModels.length}個のモデルを発見！`, '#ecfdf5', '#065f46');
            }
        } catch (err) { showConfigStatus('❌ 通信エラー', '#fef2f2', '#991b1b'); }
        finally { searchBtn.disabled = false; searchBtn.textContent = "🔍 使えるモデルを自動検索"; }
    });

    document.getElementById('save-gemini-key').addEventListener('click', async (e) => {
        e.stopPropagation();
        const testBtn = e.target;
        const key = keyInput.value.trim(); const model = modelSelect.value;
        if (!key) return showConfigStatus('❌ キーが空です', '#fef2f2', '#991b1b');
        if (!model || model.includes('↑')) return showConfigStatus('❌ 先に検索ボタンを押してください', '#fef2f2', '#991b1b');

        testBtn.disabled = true; showConfigStatus(`⏳ [${model}] でテスト中...`, '#fffbeb', '#92400e');
        try {
            const res = await fetch(`https://generativelanguage.googleapis.com/v1beta/models/${model}:generateContent?key=${key}`, {
                method: 'POST', headers: { 'Content-Type': 'application/json' },
                body: JSON.stringify({ contents: [{ parts: [{ text: "Hello" }] }] })
            });
            const data = await res.json();
            if (res.ok && data.candidates) {
                await storageSet('GEMINI_API_KEY', key);
                await storageSet('GEMINI_MODEL', model);
                showConfigStatus('✨ 保存＆テスト成功！準備完了', '#ecfdf5', '#065f46');
                dismissApiKeyBanner();
            } else { showConfigStatus('❌ テスト失敗', '#fef2f2', '#991b1b'); }
        } catch (err) { showConfigStatus('❌ 通信エラー', '#fef2f2', '#991b1b'); }
        finally { testBtn.disabled = false; }
    });

    // ポータル設定の検証 & 保存ボタン
    document.getElementById('portal-validate-btn').addEventListener('click', async (e) => {
        e.stopPropagation();
        const btn = e.target;
        const url = document.getElementById('portal-shop-url').value.trim();
        if (!url) return showPortalStatus('❌ URLを入力してください', '#fef2f2', '#991b1b');

        btn.disabled = true; btn.textContent = '⏳ 検証中...';
        showPortalStatus('⏳ 店舗ページを取得中...', '#fffbeb', '#92400e');

        const result = await validateAndSavePortalConfig(url);

        if (result.ok) {
            showPortalStatus(`✅ 設定完了！店舗${result.autonum}（キャスト${result.castCount}名検出）`, '#ecfdf5', '#065f46');
            document.getElementById('portal-current-status').innerHTML =
                `<div class="portal-status" style="background:#ecfdf5;color:#065f46;">✅ 店舗 ${result.autonum}</div>`;
        } else {
            showPortalStatus(`❌ ${result.error}`, '#fef2f2', '#991b1b');
        }

        btn.disabled = false; btn.textContent = '🔍 検証 & 保存';
    });

    // --- Anthropic APIキー保存 ---
    const anthropicKeyInput = document.getElementById('anthropic-api-key');
    const savedAnthropicKey = await storageGet('ANTHROPIC_API_KEY');
    if (savedAnthropicKey) anthropicKeyInput.value = savedAnthropicKey;

    const showAnthropicStatus = (msg, bg, color) => {
        const el = document.getElementById('anthropic-test-status');
        el.innerText = msg; el.style.display = 'block'; el.style.backgroundColor = bg; el.style.color = color;
        setTimeout(() => { if(el) el.style.display = 'none'; }, 4000);
    };

    document.getElementById('save-anthropic-key').addEventListener('click', async (e) => {
        e.stopPropagation();
        const key = anthropicKeyInput.value.trim();
        if (!key) return showAnthropicStatus('❌ キーが空です', '#fef2f2', '#991b1b');
        if (!key.startsWith('sk-ant-')) return showAnthropicStatus('❌ sk-ant- で始まるキーを入力してください', '#fef2f2', '#991b1b');

        // 接続テスト（軽量リクエスト）
        const saveBtn = document.getElementById('save-anthropic-key');
        saveBtn.disabled = true; saveBtn.textContent = '🔄 接続テスト中...';
        try {
            const testRes = await new Promise((resolve, reject) => {
                chrome.runtime.sendMessage({
                    type: 'FETCH_ANTHROPIC_API',
                    apiKey: key,
                    body: { model: 'claude-sonnet-4-20250514', max_tokens: 10, messages: [{ role: 'user', content: 'ping' }] }
                }, (res) => {
                    if (chrome.runtime.lastError) reject(new Error(chrome.runtime.lastError.message));
                    else resolve(res);
                });
            });
            if (!testRes?.ok) throw new Error(testRes?.error || '接続失敗');
            await storageSet('ANTHROPIC_API_KEY', key);
            showAnthropicStatus('✅ 接続OK・保存しました', '#ecfdf5', '#065f46');
        } catch (err) {
            showAnthropicStatus(`❌ 接続失敗: ${err.message}`, '#fef2f2', '#991b1b');
        } finally {
            saveBtn.disabled = false; saveBtn.textContent = '💾 保存';
        }
    });

    // --- アカウント背景色 カラーピッカー初期化 ---
    initAccountColorPicker();
};

/** アカウント背景色のカラーピッカーを（再）描画する */
const initAccountColorPicker = async () => {
    const picker = document.getElementById('account-color-picker');
    const nameEl = document.getElementById('account-color-name');
    if (!picker) return;

    const accountId = getAccountId();
    const accountName = getAccountDisplayName();
    if (nameEl) nameEl.textContent = accountName;

    // スウォッチ定義
    const swatches = [
        { key: 'none',   label: 'なし',       bg: '#f3f4f6', border: '#d1d5db' },
        { key: 'yellow', label: '黄色',       bg: '#fef08a', border: '#facc15' },
        { key: 'pink',   label: 'ピンク',     bg: '#fbcfe8', border: '#ec4899' },
        { key: 'blue',   label: '青',         bg: '#bfdbfe', border: '#3b82f6' },
        { key: 'green',  label: '緑',         bg: '#bbf7d0', border: '#22c55e' },
        { key: 'purple', label: '紫',         bg: '#e9d5ff', border: '#a855f7' },
        { key: 'orange', label: 'オレンジ',   bg: '#fed7aa', border: '#f97316' },
    ];

    const colors = await storageGet('LINE_ACCOUNT_COLORS', {});
    const currentColor = (accountId && colors[accountId]?.color) || 'none';

    picker.innerHTML = '';
    for (const s of swatches) {
        const el = document.createElement('div');
        el.className = 'account-color-swatch' + (s.key === currentColor ? ' selected' : '');
        el.title = s.label;
        el.dataset.color = s.key;
        el.style.backgroundColor = s.bg;
        if (s.key !== 'none') el.style.borderColor = s.border;
        picker.appendChild(el);
    }

    // クリックハンドラ（イベントデリゲーション）
    picker.onclick = async (e) => {
        e.stopPropagation();
        const swatch = e.target.closest('.account-color-swatch');
        if (!swatch || !accountId) return;

        picker.querySelectorAll('.account-color-swatch').forEach(s => s.classList.remove('selected'));
        swatch.classList.add('selected');

        const c = await storageGet('LINE_ACCOUNT_COLORS', {});
        c[accountId] = { color: swatch.dataset.color, name: accountName };
        await storageSet('LINE_ACCOUNT_COLORS', c);
        applyAccountBgTint();
    };
};

/** アカウントごとの背景テーマ（うっすらオーバーレイ）を適用 */
const applyAccountBgTint = async () => {
    const accountId = getAccountId();
    const colors = await storageGet('LINE_ACCOUNT_COLORS', {});
    const colorKey = (accountId && colors[accountId]?.color) || 'none';

    let overlay = document.getElementById('account-bg-tint-overlay');

    if (colorKey === 'none') {
        if (overlay) overlay.remove();
        return;
    }

    const rgbaMap = {
        yellow: 'rgba(255, 235, 59, 0.065)',
        pink:   'rgba(233, 30, 99, 0.05)',
        blue:   'rgba(33, 150, 243, 0.05)',
        green:  'rgba(76, 175, 80, 0.05)',
        purple: 'rgba(156, 39, 176, 0.05)',
        orange: 'rgba(255, 152, 0, 0.065)',
    };

    const rgba = rgbaMap[colorKey];
    if (!rgba) return;

    if (!overlay) {
        overlay = document.createElement('div');
        overlay.id = 'account-bg-tint-overlay';
        document.body.appendChild(overlay);
    }
    overlay.style.backgroundColor = rgba;
};

// チャット履歴 文字倍率コントロール
const applyChatZoom = () => {
    let styleEl = document.getElementById('chat-zoom-dynamic');
    if (!styleEl) {
        styleEl = document.createElement('style');
        styleEl.id = 'chat-zoom-dynamic';
        document.head.appendChild(styleEl);
    }
    const z = _chatZoomLevel / 100;
    styleEl.textContent = `.chat-zoom-target { zoom: ${z} !important; }`;

    // コンテナ検出
    let container = document.querySelector('.chat-zoom-target');
    if (!container || !container.isConnected) {
        // .chat-item-text からスクロール可能な親コンテナを探す
        document.querySelectorAll('.chat-zoom-target').forEach(e => e.classList.remove('chat-zoom-target'));
        container = null;
        const chatEl = document.querySelector('.chat-item-text');
        if (chatEl) {
            let el = chatEl.parentElement;
            while (el && el !== document.body) {
                if (el.classList.contains('list-group')) break;
                const s = getComputedStyle(el);
                if (s.overflowY === 'auto' || s.overflowY === 'scroll') {
                    el.classList.add('chat-zoom-target');
                    container = el;
                    break;
                }
                el = el.parentElement;
            }
        }
    }

    // コントロールをチャットエリア右上に配置
    const ctrl = document.getElementById('chat-zoom-control');
    if (ctrl && container) {
        const rect = container.getBoundingClientRect();
        ctrl.style.top = `${Math.round(rect.top + 4)}px`;
        ctrl.style.right = `${Math.round(window.innerWidth - rect.right + 8)}px`;
    }
};

let _chatZoomCreating = false;
const createChatZoomControl = async () => {
    if (document.getElementById('chat-zoom-control') || _chatZoomCreating) return;
    _chatZoomCreating = true;
    try {
    _chatZoomLevel = await storageGet('LINE_CHAT_ZOOM', 100);
    if (document.getElementById('chat-zoom-control')) return; // awaitの間に作られた場合

    const ctrl = document.createElement('div');
    ctrl.id = 'chat-zoom-control';
    ctrl.innerHTML = `
        <span class="zoom-label">文字</span>
        <button class="zoom-btn" data-action="minus">\u2212</button>
        <span class="zoom-value">${_chatZoomLevel}%</span>
        <button class="zoom-btn" data-action="plus">\uff0b</button>
    `;
    document.body.appendChild(ctrl);

    const valEl = ctrl.querySelector('.zoom-value');
    const updateZoom = async (newLevel) => {
        _chatZoomLevel = Math.max(50, Math.min(200, newLevel));
        valEl.textContent = `${_chatZoomLevel}%`;
        applyChatZoom();
        await storageSet('LINE_CHAT_ZOOM', _chatZoomLevel);
    };

    ctrl.addEventListener('click', (e) => {
        const btn = e.target.closest('.zoom-btn');
        if (btn) {
            updateZoom(_chatZoomLevel + (btn.dataset.action === 'plus' ? 10 : -10));
            return;
        }
        // パーセンテージ表示クリックで100%にリセット
        if (e.target.closest('.zoom-value') && _chatZoomLevel !== 100) {
            updateZoom(100);
        }
    });

    applyChatZoom();
    } finally { _chatZoomCreating = false; }
};


// サイドバー幅リサイズ機能（幅を保存・復元 + ドラッグリサイズ）
let _sidebarResizeCreating = false;
const setupSidebarResizer = async () => {
    if (_sidebarResizeCreating) return;
    _sidebarResizeCreating = true;
    try {
    // サイドバーコンテナを動的に検出
    const findSidebar = () => {
        const chatRow = document.querySelector('.list-group-item-chat');
        if (!chatRow) return null;
        let el = chatRow.parentElement;
        while (el && el !== document.body) {
            // リストの親を辿り、幅が固定されていそうなカラム要素を探す
            const w = el.getBoundingClientRect().width;
            if (w > 100 && w < 600 && el.parentElement &&
                el.parentElement.getBoundingClientRect().width > w + 200) {
                return el;
            }
            el = el.parentElement;
        }
        return null;
    };

    // 少し待ってからDOMを検索（SPAの描画完了を待つ）
    await new Promise(r => setTimeout(r, 1500));
    const sidebar = findSidebar();
    if (!sidebar || document.getElementById('sidebar-resize-handle')) return;

    // サイドバーの位置をrelativeに（ハンドル配置用）
    sidebar.style.position = 'relative';
    sidebar.style.flexShrink = '0';
    sidebar.style.overflow = 'hidden';
    sidebar.style.transition = 'none';

    // ドラッグハンドルを追加
    const handle = document.createElement('div');
    handle.id = 'sidebar-resize-handle';
    sidebar.appendChild(handle);

    const MIN_WIDTH = 52;   // アイコンのみ
    const MAX_WIDTH = 500;
    const ICON_THRESHOLD = 80; // この幅以下でアイコンモードに切り替え

    // 保存された幅を復元
    const savedWidth = await storageGet('LINE_SIDEBAR_WIDTH', null);
    if (savedWidth && savedWidth >= MIN_WIDTH && savedWidth <= MAX_WIDTH) {
        sidebar.style.width = `${savedWidth}px`;
        sidebar.style.minWidth = `${savedWidth}px`;
        sidebar.style.maxWidth = `${savedWidth}px`;
        if (savedWidth <= ICON_THRESHOLD) {
            sidebar.classList.add('sidebar-icon-mode');
        }
    }

    // ドラッグ処理
    let dragging = false;
    let startX = 0;
    let startW = 0;

    handle.addEventListener('mousedown', (e) => {
        e.preventDefault();
        dragging = true;
        startX = e.clientX;
        startW = sidebar.getBoundingClientRect().width;
        handle.classList.add('dragging');
        document.body.style.cursor = 'col-resize';
        document.body.style.userSelect = 'none';
    });

    document.addEventListener('mousemove', (e) => {
        if (!dragging) return;
        const dx = e.clientX - startX;
        let newW = Math.max(MIN_WIDTH, Math.min(MAX_WIDTH, startW + dx));
        sidebar.style.width = `${newW}px`;
        sidebar.style.minWidth = `${newW}px`;
        sidebar.style.maxWidth = `${newW}px`;
        if (newW <= ICON_THRESHOLD) {
            sidebar.classList.add('sidebar-icon-mode');
        } else {
            sidebar.classList.remove('sidebar-icon-mode');
        }
    });

    document.addEventListener('mouseup', async () => {
        if (!dragging) return;
        dragging = false;
        handle.classList.remove('dragging');
        document.body.style.cursor = '';
        document.body.style.userSelect = '';
        const finalW = Math.round(sidebar.getBoundingClientRect().width);
        await storageSet('LINE_SIDEBAR_WIDTH', finalW);
    });
    } finally { _sidebarResizeCreating = false; }
};

// ==========================================
// 【4】AI解析ロジック (Gemini API)
// ==========================================

let _chatCtxCache = null;
let _chatCtxCacheTime = 0;
const CHAT_CTX_CACHE_TTL = 200; // ms — 同一レンダーサイクル内はキャッシュを返す

const getChatHistoryContext = () => {
    const now = Date.now();
    if (_chatCtxCache && (now - _chatCtxCacheTime) < CHAT_CTX_CACHE_TTL) {
        return _chatCtxCache;
    }

    const nEl = document.querySelector('h3.h4 .text-break-all');
    if (!nEl) return { customerName: "", customerId: "", chatHistory: "", isResolved: false };

    const rawNameText = nEl.textContent.trim();
    const customerName = rawNameText.split('(')[0].replace(/(さん|様)$/, '').trim();
    const ageMatch = rawNameText.match(/\((\d+)\)/);
    const customerId = ageMatch ? `${customerName}(${ageMatch[1]})` : customerName;

    let isResolved = false;
    const headerWrapper = nEl.closest('.border-bottom') || nEl.parentElement?.parentElement;
    if (headerWrapper && headerWrapper.textContent.includes('対応済み')) isResolved = true;
    const activeListRow = document.querySelector('.list-group-item-chat.active, .list-group-item-action.active, .list-group-item.active');
    if (activeListRow && activeListRow.textContent.includes('対応済み')) isResolved = true;

    const chatElements = document.querySelectorAll('.chat-item-text, .text-break-all, .message-content, .text-center, .text-muted, .badge');

    let currentYear = new Date().getFullYear();
    let currentMonth = new Date().getMonth() + 1;
    let chatHistoryArray = [];

    Array.from(chatElements).forEach(el => {
        if (el.closest('.list-group') || el.closest('.list-group-item-action') || el.closest('#my-sticky-template-zone') || el.closest('a')) return;

        const text = el.innerText.trim();
        if (!text) return;

        if (text.length <= 25 && el.matches('.text-center, .text-muted, .badge')) {
            const dateMatch = text.match(/^(20\d{2})[\/\年\-]0?(\d{1,2})[\/\月\-]/);
            if (dateMatch) {
                currentYear = parseInt(dateMatch[1], 10);
                currentMonth = parseInt(dateMatch[2], 10);
            }
        }

        if (el.matches('.chat-item-text, .text-break-all, .message-content')) {
            if (!text.includes('Enterで送信') && !text.includes('未読メッセージ')) {
                chatHistoryArray.push(`[DATE:${currentYear}/${currentMonth}]\n${text}`);
            }
        }
    });

    let chatHistory = chatHistoryArray.join('\n---\n');
    if (chatHistory.length > 8000) chatHistory = chatHistory.slice(-8000);
    const result = { customerName, customerId, chatHistory, isResolved };
    _chatCtxCache = result;
    _chatCtxCacheTime = Date.now();
    return result;
};

const generatePrompt = async (customerName, chatHistory) => {
    const casts = await storageGet('LINE_CASTS', []);
    const castListStr = casts.map(c => `No.${c.no} ${c.lastName}${c.firstName ? `(下: ${c.firstName})` : ''}`).join(', ');

    return `あなたは店舗の予約・顧客対応を管理する優秀なAIアシスタントです。
以下のチャット履歴（下に行くほど最新）を読み取り、現在の「お客様とスタッフの会話の状況（インテント）」を判定し、必要な情報を抽出してください。

### 基本情報
- 現在日時: ${new Date().toLocaleString('ja-JP')}
- お客様名(LINE登録名): ${customerName}

### 在籍キャスト一覧 (No. 苗字 または フルネーム情報)
${castListStr || "※現在未登録"}

### キャスト特定のルール
- 履歴に登場する名前と【在籍キャスト一覧】を照らし合わせてキャストを特定してください。
- 顧客がフルネーム（例：山田花子）で呼んだ場合、一覧の「山田」の下の名前が「花子」であると学習してください。その場合、出力の4行目に \`UPDATE_CAST: No.〇〇 苗字 下の名前\` と出力してください。
- 顧客が下の名前（例：花子）だけで呼んだ場合、一覧から下の名前が一致するキャストを特定してください。
- 顧客がフルネームや下の名前で指定してきた場合、過去の履歴に関わらず必ず「本指名」としてください。
- 最終的な予約情報のキャスト名は、一覧の「No.」と「苗字」を使い \`■ No.〇〇 苗字さん 本/初指名\` のように出力してください（予約出力に下の名前は不要です）。
- TARGET_CASTは、必ず履歴の**一番下（最新）のやり取り**で話題に出ているキャストにしてください。過去の予約で登場したキャストと混同しないよう強く注意してください。

### インテント分類
- [BOOKED] : スタッフが案内時間やコースを提示し、お客様がそれを「了承・合意」した状況（その後に割引や確認事項などのやり取りが続いていても、時間とコースが確定していればBOOKEDと判定してください）。
- [AVAILABILITY] : お客様が空き状況や最短での案内可能時間などを問い合わせている状況。
- [CONFIRM] : お客様から来店直前の到着連絡や確認連絡が来た状況。（「向かってます」「着きました」「遅れます」など）
- [CANCEL] : お客様が来店を見送る意向を示した状況。
- [OTHER] : 上記のどれにも当てはまらない。

### 出力フォーマット（厳守）
1行目に必ずインテントを \`INTENT: [分類]\` の形式で出力。
2行目に、**「一番最後（最新）のやり取り」**で話題に上がっている特定のキャストがいれば \`TARGET_CAST: No.〇〇 苗字\` の形式で出力（過去の会話のキャストは無視すること。ただし、到着確認やキャンセルの話題など、直近の文言に名前がなくても「直前の予約のキャスト」に関する話だと分かる場合は、そのキャストを出力すること。特定できない場合は \`TARGET_CAST: NONE\` と出力）。
3行目に、顧客が希望している予約日を推測し \`TARGET_DATE: [日付]\` の形式で出力。
  - 「今日」「今から」「空いてますか」など、当日の話題の場合は必ず \`TARGET_DATE: TODAY\` と出力（現在日時に基づく）。
  - 「明日」の話題の場合は必ず \`TARGET_DATE: TOMORROW\` と出力。
  - 明確な日付の指定(例:2/25)があれば \`TARGET_DATE: 2/25\` と出力。
  - いずれにも該当しない、または特定できない場合は \`TARGET_DATE: ANY\` と出力（過去の会話の古い日付に引っ張られないこと）。
インテントが \`[BOOKED]\` の場合のみ、5行目以降に以下を出力。（新しい下の名前が判明した場合のみ UPDATE_CAST を含める）

INTENT: [分類]
TARGET_CAST: No.〇〇 苗字
TARGET_DATE: TODAY
UPDATE_CAST: No.〇〇 苗字 下の名前  <- ※判明・学習した場合のみ出力
■ 〇月〇日(曜)
■ 〇:〇
■ No.〇〇 苗字さん 〇〇指名
■ 〇〇分コース {※+5分特典がある場合のみ「 +5分」と追記}

### チャット履歴
<chat_history>
${chatHistory}
</chat_history>`;
};

// =========================================================
// ⚠️ 注意：以下の関数(updateCastData)は元コードに存在しませんでした。
// エラーを防ぐため、chrome.storage を更新する基本的な処理を補完しています。
// =========================================================
const updateCastData = async (no, lastName, firstName) => {
    let casts = await storageGet('LINE_CASTS', []);
    let targetCast = casts.find(c => c.no === no && c.lastName === lastName);
    if (targetCast) {
        targetCast.firstName = firstName;
        await storageSet('LINE_CASTS', casts);
        console.log(`✅ キャストの名前を学習・更新しました: No.${no} ${lastName} ${firstName}`);
    }
};

// AIエラー時のトースト表示
const showAiErrorToast = (msg) => {
    const existing = document.querySelector('.ai-error-toast');
    if (existing) existing.remove();
    const toast = document.createElement('div');
    toast.className = 'ai-error-toast';
    toast.style.cssText = 'position:fixed;top:20px;right:20px;z-index:9999999;background:#dc2626;color:#fff;padding:10px 16px;border-radius:10px;font-size:13px;font-weight:500;box-shadow:0 4px 16px rgba(0,0,0,0.25);opacity:1;transition:opacity 0.6s ease;pointer-events:none;max-width:360px;line-height:1.5;';
    toast.textContent = msg;
    document.body.appendChild(toast);
    setTimeout(() => { toast.style.opacity = '0'; }, 4500);
    setTimeout(() => { toast.remove(); }, 5300);
};

const executeAIRequest = async (prompt, apiKey, model) => {
    const res = await fetch(`https://generativelanguage.googleapis.com/v1beta/models/${model}:generateContent?key=${apiKey}`, {
        method: 'POST', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ contents: [{ parts: [{ text: prompt }] }], generationConfig: { temperature: 0.1, topP: 0.8 } })
    });
    if (res.status === 429) throw new Error('API制限中');
    if (res.status === 401 || res.status === 403) {
        showAiErrorToast('🔑 APIキーが無効です。左下の⚙️から設定を確認してください');
        throw new Error('APIキー認証エラー');
    }
    const data = await res.json();
    if (!res.ok) {
        const errMsg = data?.error?.message || `HTTP ${res.status}`;
        showAiErrorToast(`❌ AI通信エラー: ${errMsg}`);
        throw new Error('API Error');
    }

    const aiText = data.candidates?.[0]?.content?.parts?.[0]?.text?.trim() || "";

    let intent = "OTHER";
    const intentMatch = aiText.match(/^INTENT:\s*\[?([A-Z]+)\]?/i);
    if (intentMatch) intent = intentMatch[1].toUpperCase();

    let targetCast = "NONE";
    const targetCastMatch = aiText.match(/^TARGET_CAST:\s*(.*)$/m);
    if (targetCastMatch) {
        targetCast = targetCastMatch[1].trim();
        if (targetCast.includes("NONE")) targetCast = "NONE";
    }

    let targetDate = "ANY";
    const targetDateMatch = aiText.match(/^TARGET_DATE:\s*(.*)$/m);
    if (targetDateMatch) {
        targetDate = targetDateMatch[1].trim();
    }

    const updateCastMatch = aiText.match(/^UPDATE_CAST:\s*(No\.\d+|\d+)\s+([^\s]+)\s+([^\s]+)/m);
    if (updateCastMatch) {
        let no = updateCastMatch[1].replace('No.', '');
        let lastName = updateCastMatch[2];
        let firstName = updateCastMatch[3];
        await updateCastData(no, lastName, firstName); // ← この関数が未定義でした
    }

    const rawLines = aiText.match(/^■.*$/gm) || [];

    // 曜日の修正: AIが出力した曜日をJavaScriptで再計算して上書きする
    // AIは曜日を間違えることがあるため、日付から確実に算出する
    const DOW = ['日','月','火','水','木','金','土'];
    const now = new Date();
    const lines = rawLines.map(line => {
        // "■ 2月27日(木)" のような行をマッチ（曜日部分を再計算）
        return line.replace(
            /(■[\s　]*)(\d{1,2})月(\d{1,2})日\([日月火水木金土]\)/,
            (match, prefix, monthStr, dayStr) => {
                const m = parseInt(monthStr, 10);
                const d = parseInt(dayStr, 10);
                // 年の決定：予約は常に未来なので、同月日が過去なら翌年とする
                let year = now.getFullYear();
                const candidate = new Date(year, m - 1, d);
                const startOfToday = new Date(now.getFullYear(), now.getMonth(), now.getDate());
                if (candidate < startOfToday) {
                    year += 1;
                }
                const corrected = new Date(year, m - 1, d);
                const correctDow = DOW[corrected.getDay()];
                console.log(`✅ 曜日補正: ${m}月${d}日 AI出力→ ${match} 補正後→ ${prefix}${m}月${d}日(${correctDow})`);
                return `${prefix}${m}月${d}日(${correctDow})`;
            }
        );
    });

    return { intent, lines, targetCast, targetDate };
};

const updateTemplateButtonsWithTime = (timeStr) => {
    const btns = document.querySelectorAll('.my-template-btn');
    btns.forEach(btn => {
        const title = btn.getAttribute('data-original-title') || btn.textContent;
        if (!btn.hasAttribute('data-original-title')) {
            btn.setAttribute('data-original-title', title);
        }

        if (timeStr && (title.includes('最短') || title.includes('案内'))) {
            btn.classList.add('has-time-badge');
            btn.setAttribute('data-suggested-time', timeStr);
        } else {
            btn.classList.remove('has-time-badge');
            btn.removeAttribute('data-suggested-time');
        }
    });
};

const updateTargetCastScheduleUI = async () => {
    let schedulePanel = document.getElementById('target-cast-schedule-panel');
    if (!schedulePanel) return;

    const currentContext = getChatHistoryContext();
    const [saved, allCastsDB, _intervalsObj] = await Promise.all([
        storageGet('LINE_RESERVATIONS', []),
        storageGet('LINE_CASTS', []),
        storageGet('LINE_CAST_INTERVALS')
    ]);
    const nowTime = Date.now();

    let workingTargetCast = currentTargetCast;
    let workingTargetDate = currentTargetDate;

    if (!workingTargetCast || workingTargetCast === 'NONE') {
        const customerFutureRes = saved.filter(r => {
            if (r.endTime < nowTime) return false;
            return (currentContext.customerId && r.customerId === currentContext.customerId) ||
                   (!currentContext.customerId && r.customerName === currentContext.customerName);
        }).sort((a, b) => a.startTime - b.startTime);

        if (customerFutureRes.length > 0) {
            workingTargetCast = customerFutureRes[0].castName;

            const resDate = new Date(customerFutureRes[0].startTime);
            const now = new Date();
            const tomorrow = new Date(now);
            tomorrow.setDate(now.getDate() + 1);

            if (resDate.getDate() === now.getDate() && resDate.getMonth() === now.getMonth() && resDate.getFullYear() === now.getFullYear()) {
                workingTargetDate = 'TODAY';
            } else if (resDate.getDate() === tomorrow.getDate() && resDate.getMonth() === tomorrow.getMonth() && resDate.getFullYear() === tomorrow.getFullYear()) {
                workingTargetDate = 'TOMORROW';
            } else {
                workingTargetDate = `${resDate.getMonth() + 1}/${resDate.getDate()}`;
            }
        } else {
            schedulePanel.classList.remove('show');
            currentSuggestedTime = null;
            updateTemplateButtonsWithTime(null);
            return;
        }
    }

    const { noStr: targetNoStr, name: targetName } = parseCastName(workingTargetCast);
    if (!targetNoStr && !targetName) {
        schedulePanel.classList.remove('show');
        currentSuggestedTime = null;
        updateTemplateButtonsWithTime(null);
        return;
    }

    const now = new Date();
    let targetYear = now.getFullYear();
    let targetMonth = -1;
    let targetDateNum = -1;

    let isSpecificDate = false;
    let dateLabel = '直近の予定';
    let isTodayTheme = false;
    let isTomorrowTheme = false;

    if (workingTargetDate === 'TODAY') {
        isSpecificDate = true;
        targetMonth = now.getMonth();
        targetDateNum = now.getDate();
        isTodayTheme = true;
        dateLabel = '本日';
    } else if (workingTargetDate === 'TOMORROW') {
        isSpecificDate = true;
        const tmr = new Date(now);
        tmr.setDate(now.getDate() + 1);
        targetYear = tmr.getFullYear();
        targetMonth = tmr.getMonth();
        targetDateNum = tmr.getDate();
        isTomorrowTheme = true;
        dateLabel = '明日';
    } else if (workingTargetDate && workingTargetDate !== 'ANY') {
        const dateMatch = workingTargetDate.match(/^(\d{1,2})\/(\d{1,2})$/);
        if (dateMatch) {
            isSpecificDate = true;
            targetMonth = parseInt(dateMatch[1], 10) - 1;
            targetDateNum = parseInt(dateMatch[2], 10);

            if (targetMonth < now.getMonth() - 1) targetYear += 1;

            // もし指定された日付が「今日より前の過去日」であれば、「TODAY（本日）」として扱う防御策
            const startOfToday = new Date(now.getFullYear(), now.getMonth(), now.getDate(), 0, 0, 0).getTime();
            const startOfTarget = new Date(targetYear, targetMonth, targetDateNum, 0, 0, 0).getTime();

            if (startOfTarget < startOfToday) {
                workingTargetDate = 'TODAY';
                targetMonth = now.getMonth();
                targetDateNum = now.getDate();
                targetYear = now.getFullYear();
                isTodayTheme = true;
                dateLabel = '本日';
            } else {
                dateLabel = `${targetMonth + 1}/${targetDateNum}`;

                if (targetYear === now.getFullYear() && targetMonth === now.getMonth() && targetDateNum === now.getDate()) {
                    isTodayTheme = true;
                    dateLabel = '本日';
                } else {
                    const tmr = new Date(now);
                    tmr.setDate(now.getDate() + 1);
                    if (targetYear === tmr.getFullYear() && targetMonth === tmr.getMonth() && targetDateNum === tmr.getDate()) {
                        isTomorrowTheme = true;
                        dateLabel = '明日';
                    }
                }
            }
        }
    }

    let filterStart = 0;
    let filterEnd = Infinity;

    if (isSpecificDate) {
        const startOfDay = new Date(targetYear, targetMonth, targetDateNum, 0, 0, 0).getTime();
        const endOfDay = new Date(targetYear, targetMonth, targetDateNum, 23, 59, 59, 999).getTime();
        filterStart = startOfDay;
        filterEnd = endOfDay;
    } else {
        filterStart = new Date(now.getFullYear(), now.getMonth(), now.getDate(), 0, 0, 0).getTime();
    }

    let theme = {
        bg: '#f9fafb', border: '#e5e7eb', header: '#374151',
        hlBg: '#f3f4f6', hlBorder: '#d1d5db', hlText: '#374151', hlTime: '#4b5563', rowLine: '#e5e7eb'
    };
    if (isTodayTheme) {
        theme = {
            bg: '#fffbeb', border: '#fde68a', header: '#b45309',
            hlBg: '#fef3c7', hlBorder: '#fcd34d', hlText: '#b45309', hlTime: '#d97706', rowLine: '#fde68a'
        };
    } else if (isTomorrowTheme) {
        theme = {
            bg: '#eff6ff', border: '#bfdbfe', header: '#1d4ed8',
            hlBg: '#dbeafe', hlBorder: '#93c5fd', hlText: '#1d4ed8', hlTime: '#2563eb', rowLine: '#bfdbfe'
        };
    }

    schedulePanel.style.background = theme.bg;
    schedulePanel.style.borderColor = theme.border;

    let targetReservations = saved.filter(r => {
        if (r.startTime > filterEnd || r.endTime < filterStart) return false;

        const rCastInfo = parseCastName(r.castName);
        if (rCastInfo.noStr && targetNoStr) {
            return rCastInfo.noStr === targetNoStr;
        } else {
            return r.castName.includes(targetName);
        }
    }).sort((a, b) => a.startTime - b.startTime);

    // パネル用: キャストの満了状態を取得
    const { noStr: panelNoStr, name: panelName } = parseCastName(workingTargetCast);
    const panelDbCast = allCastsDB.find(c => panelNoStr ? parseInt(c.no,10) === parseInt(panelNoStr,10) : (c.lastName === panelName || (c.lastName + c.firstName) === panelName));
    const panelIsBooked = !!(panelDbCast?.isFullyBooked);
    // 時間外判定: 本日テーマかつシフト終了時刻を過ぎている場合
    const panelIsOffHours = isTodayTheme && !panelIsBooked && panelDbCast?.shiftEnd
        && (new Date(panelDbCast.shiftEnd).toDateString() === new Date().toDateString())
        && Date.now() > panelDbCast.shiftEnd;
    const panelFbClass  = panelIsBooked ? 'is-full' : (panelIsOffHours ? 'is-off-hours' : 'is-available');
    const panelFbText   = panelIsBooked ? '満了' : (panelIsOffHours ? '時間外' : '受付中');
    const panelCastNo   = panelDbCast?.no || '';

    // シフト時刻文字列を組み立て（本日→shiftStart/End、明日→tomorrowShiftStart/End）
    let panelShiftStr = '';
    if (panelDbCast) {
        const shiftS = isTodayTheme     ? panelDbCast.shiftStart         : (isTomorrowTheme ? panelDbCast.tomorrowShiftStart : null);
        const shiftE = isTodayTheme     ? panelDbCast.shiftEnd           : (isTomorrowTheme ? panelDbCast.tomorrowShiftEnd   : null);
        if (shiftS && shiftE) {
            panelShiftStr = ` ${formatTime(shiftS)}〜${formatTime(shiftE)}`;
        }
    }

    let html = `<div style="font-weight: bold; color: ${theme.header}; margin-bottom: 10px; font-size: 14px; display: flex; align-items: center; gap: 6px; flex-wrap:wrap;">💡 ${workingTargetCast}${panelShiftStr} (${dateLabel})<button type="button" class="fully-booked-toggle ${panelFbClass} cast-booked-panel-toggle" data-cast-no="${panelCastNo}" data-is-booked="${panelIsBooked}" style="font-size:11px;">${panelFbText}</button></div>`;
    if (panelIsOffHours) {
        html += `<div style="background:#f3f4f6; border:1px solid #d1d5db; border-radius:8px; padding:10px 12px; margin-bottom:10px; text-align:center; color:#6b7280; font-size:13px;">🌙 退勤済み（${formatTime(panelDbCast.shiftEnd)} 終了）</div>`;
    }

    // 「この方の他の予約」セクション: 現在チャット中の顧客の、別キャストへの未来予約を抽出
    const otherFutureRes = saved.filter(r => {
        if (r.endTime < nowTime) return false;
        // ターゲットキャストと同じキャストは除外（メインで表示済み）
        const rCastInfo = parseCastName(r.castName);
        const isSameCast = (rCastInfo.noStr && targetNoStr)
            ? rCastInfo.noStr === targetNoStr
            : (targetName && r.castName.includes(targetName));
        if (isSameCast) return false;
        // 現在のチャット相手の予約か判定
        return (currentContext.customerId && r.customerId === currentContext.customerId) ||
               (!currentContext.customerId && r.customerName === currentContext.customerName);
    }).sort((a, b) => a.startTime - b.startTime);

    let otherCastResHtml = '';
    if (otherFutureRes.length > 0) {
        const nowD = new Date();
        const tomorrowD = new Date(nowD);
        tomorrowD.setDate(nowD.getDate() + 1);
        otherCastResHtml = `<div style="margin-top:10px; padding-top:8px; border-top:1px dashed #c4b5fd;">
            <div style="font-size:12px; font-weight:bold; color:#7c3aed; background:#f3f0ff; padding:4px 8px; border-radius:4px; margin-bottom:6px;">📋 この方の他の予約</div>`;
        otherFutureRes.forEach(r => {
            const sTime = r.startTime;
            const eTime = r.endTime;
            const timeStr = formatTimeRange(sTime, eTime);
            const resDate = new Date(sTime);
            let datePrefix = '';
            if (resDate.getDate() === nowD.getDate() && resDate.getMonth() === nowD.getMonth() && resDate.getFullYear() === nowD.getFullYear()) {
                datePrefix = '本日 ';
            } else if (resDate.getDate() === tomorrowD.getDate() && resDate.getMonth() === tomorrowD.getMonth() && resDate.getFullYear() === tomorrowD.getFullYear()) {
                datePrefix = '明日 ';
            } else {
                datePrefix = `${resDate.getMonth()+1}/${resDate.getDate()} `;
            }
            let durStyle = 'background:#f3f4f6; color:#4b5563; border:1px solid #e5e7eb;';
            let nomText = '';
            if (r.nomType && r.nomType.startsWith('P')) { durStyle = 'background:#fdf2f8; color:#be185d; border:1px solid #fbcfe8;'; nomText = ' P'; }
            else if (r.nomType && r.nomType.startsWith('N')) { durStyle = 'background:#ecfdf5; color:#047857; border:1px solid #a7f3d0;'; nomText = ' N'; }
            const durationNomText = `<span style="${durStyle} padding:1px 4px; border-radius:4px; font-size:11px; font-weight:bold; margin-left:4px; white-space:nowrap; min-width:50px; display:inline-block; text-align:center;">${r.duration}分${nomText}</span>`;
            const { statusEmoji } = getReservationStatusInfo(r, nowTime);
            const safeCustomerName = r.customerName ? r.customerName.replace(/"/g, '&quot;') : '';
            const safeCustomerIdOther = r.customerId ? r.customerId.replace(/"/g, '&quot;') : safeCustomerName;
            const safeChatHrefOther = (r.chatHref || '').replace(/"/g, '&quot;');
            otherCastResHtml += `<div class="target-schedule-row" style="display:flex; align-items:center; justify-content:space-between; margin-bottom:4px; padding:4px 6px; border-bottom:1px dashed #e9d5ff; border-radius:4px;" data-customer="${safeCustomerName}" data-customer-id="${safeCustomerIdOther}" data-chat-href="${safeChatHrefOther}" title="クリックで ${safeCustomerName} 様のチャットへ遷移">
                <div style="color:#4b5563; font-size:13px; display:flex; align-items:center; gap:2px;">${statusEmoji}<span style="white-space:nowrap;">${datePrefix}${timeStr}</span>${durationNomText}</div>
                <div style="font-size:12px; color:#6d28d9; font-weight:600; white-space:nowrap; margin-left:8px;">${r.castName}</div>
            </div>`;
        });
        otherCastResHtml += `</div>`;
    }

    const futureRes = targetReservations.filter(r => r.endTime >= nowTime);

    if (targetReservations.length === 0) {
        let noResMsg = isSpecificDate ? `${dateLabel}の予約はまだありません` : `直近の未来の予約はありません`;
        html += `<div style="color: #6b7280; text-align: center; padding: 4px 0;">${noResMsg}</div>`;

        // 早めご案内判定: 予約なし＋出勤中のケース
        let showedEarlyBtn = false;
        if (isTodayTheme && panelDbCast) {
            const earlyResult = isEarlyGuidanceTarget(panelDbCast, [], nowTime);
            if (earlyResult.isTarget) {
                html += `<button type="button" class="btn-early-guidance" data-cast-name="${workingTargetCast.replace(/"/g, '&quot;')}" data-reason="${earlyResult.reason}">🟢 早めご案内 <span class="early-badge">予約なし・すぐOK</span></button>`;
                showedEarlyBtn = true;
            }
        }
        if (!showedEarlyBtn) {
            html += `
                <div style="margin-top: 12px; padding: 8px; border-top: 2px solid #10b981; font-weight: bold; color: #047857; text-align: center; background: #d1fae5; border-radius: 4px;">
                    ✨ 現在予約なし (すぐ案内可能かも)
                </div>
            `;
        }
        currentSuggestedTime = null;
        updateTemplateButtonsWithTime(null);
    } else {
        // 空き枠を算出
        const gaps = findAvailableGaps(targetReservations, nowTime);

        // 手動選択インデックスが範囲外ならリセット
        if (selectedGapSlotIndex < 0 || selectedGapSlotIndex >= gaps.length) {
            selectedGapSlotIndex = findEarliestGapIndex(gaps);
        }

        // インターバル値を早期に計算（選択中の空き枠バーの前に調整バッジを表示するため）
        const intervalMins = (!panelIsBooked && _intervalsObj && typeof _intervalsObj === 'object' && _intervalsObj.data && _intervalsObj.date === getTodayString()) ? (_intervalsObj.data[workingTargetCast] || 0) : 0;

        let prevEndTime = null;
        let gapRenderIndex = 0; // 描画済みギャップのカウント

        // ダブルブッキング検出（targetReservationsはソート済み）
        const doubleResIds = new Set();
        for (let _i = 0; _i < targetReservations.length - 1; _i++) {
            for (let _j = _i + 1; _j < targetReservations.length; _j++) {
                if (targetReservations[_j].startTime < targetReservations[_i].endTime) {
                    doubleResIds.add(targetReservations[_i].id);
                    doubleResIds.add(targetReservations[_j].id);
                } else break;
            }
        }

        // 終了済みは除外（接客中 = endTime >= nowTime は表示する）、件数上限なし
        targetReservations.filter(r => r.endTime >= nowTime).forEach((r, rIdx) => {
            const start = new Date(r.startTime);
            const sTime = start.getTime();
            const eTime = r.endTime;

            // 予約間のギャップ表示（従来のインジケーター + クリック可能な空き枠バー）
            if (prevEndTime !== null && sTime > prevEndTime) {
                const diffMins = Math.floor((sTime - prevEndTime) / 60000);
                if (diffMins > 0 && diffMins <= 720) {
                    // 30分以上の空きは選択可能な空き枠バーとして表示
                    const matchingGap = gaps.find(g => !g.isAfterLast && g.startMs === prevEndTime && g.endMs === sTime);
                    if (matchingGap) {
                        const gapIdx = gaps.indexOf(matchingGap);
                        const isSelected = gapIdx === selectedGapSlotIndex;
                        const h = Math.floor(diffMins / 60);
                        const m = diffMins % 60;
                        const durationText = h > 0 ? (m > 0 ? `${h}時間${m}分` : `${h}時間`) : `${m}分`;

                        // 選択中の空き枠の前に調整バッジを表示
                        if (isSelected) html += generateIntervalBadgeHTML(intervalMins);
                        html += `<div class="gap-slot-bar ${isSelected ? 'selected' : ''}" data-gap-index="${gapIdx}" title="この空き枠を案内目安に設定">
                            <span class="gap-slot-label">🟢 ${formatTime(prevEndTime)}〜${formatTime(sTime)} <span class="gap-slot-badge">${durationText}</span></span>
                            <span class="gap-slot-select">${isSelected ? '◀選択中' : '選択'}</span>
                        </div>`;
                    } else {
                        // 30分未満の空き → 従来のインジケーター（選択不可）
                        html += generateGapIndicatorHTML(prevEndTime, sTime);
                    }
                }
            }
            prevEndTime = eTime;

            const timeStr = formatTimeRange(sTime, eTime);
            const dateStr = '';

            let durStyle = 'background:#f3f4f6; color:#4b5563; border:1px solid #e5e7eb;';
            let nomText = '';
            if (r.nomType === 'P') { durStyle = 'background:#fdf2f8; color:#be185d; border:1px solid #fbcfe8;'; nomText = ' P'; }
            else if (r.nomType === 'N') { durStyle = 'background:#ecfdf5; color:#047857; border:1px solid #a7f3d0;'; nomText = ' N'; }

            let durationNomText = `<span style="${durStyle} padding:1px 4px; border-radius:4px; font-size:11px; font-weight:bold; margin-left:4px; white-space:nowrap; min-width:50px; display:inline-block; text-align:center;">${r.duration}分${nomText}</span>`;

            const isCurrentCustomer = (currentContext.customerId && r.customerId === currentContext.customerId) || (!currentContext.customerId && r.customerName === currentContext.customerName);

            let rowStyle = `border-bottom-color: ${theme.rowLine}; display:flex; justify-content:space-between; align-items:center; margin-bottom:6px; padding-bottom:6px; border-bottom-style:dashed; border-bottom-width:1px;`;
            let custStyle = `font-weight:600; flex:1; text-align:right; margin-left:8px; white-space:nowrap; overflow:hidden; text-overflow:ellipsis;`;
            let custText = `${r.customerName} 様`;

            const { statusEmoji, isClickable } = getReservationStatusInfo(r, nowTime);

            if (isCurrentCustomer) {
                rowStyle += ` background-color: ${theme.hlBg}; padding: 6px 8px; margin: 2px -8px; border-radius: 6px; border: 1px solid ${theme.header}; border-bottom-style: solid; position: relative; z-index: 10;`;
                custStyle += ` color: ${theme.header}; font-weight: 800;`;
                // テキストは変えずにハイライトのみ（名前が隠れるためテキスト書き換えを廃止）
            }

            const isDouble = doubleResIds.has(r.id);
            if (isDouble) {
                rowStyle += ` border-left: 3px solid #ef4444; padding-left: 6px;`;
                if (!isCurrentCustomer) rowStyle += ` background-color: #fff1f2;`;
            }

            const statusHtml = `<span class="${isClickable ? 'target-status-toggle' : ''}" ${isClickable ? `data-id="${r.id}" data-confirmed="${r.isConfirmed}" style="cursor:pointer;" title="クリックで確認済/未確認を切り替え"` : ''} style="margin-right:4px; user-select:none;">${statusEmoji}</span>`;
            const safeCustomerName = r.customerName ? r.customerName.replace(/"/g, '&quot;') : '';
            const safeCustomerId   = r.customerId   ? r.customerId.replace(/"/g, '&quot;')   : safeCustomerName;
            const safeChatHrefPanel = (r.chatHref || '').replace(/"/g, '&quot;');
            const doublePanelBadge = isDouble ? `<span style="background:#ef4444; color:white; font-size:10px; font-weight:bold; padding:1px 4px; border-radius:3px; margin-left:4px; white-space:nowrap;">⚠️被り</span>` : '';

            html += `<div class="target-schedule-row" style="${rowStyle}" data-customer="${safeCustomerName}" data-customer-id="${safeCustomerId}" data-chat-href="${safeChatHrefPanel}" title="クリックで ${safeCustomerName} 様のチャットへ遷移">
                <div style="display:flex; align-items:center; color:#4b5563;">
                    ${statusHtml}
                    <span style="white-space:nowrap;">${dateStr}${timeStr}</span> ${durationNomText}${doublePanelBadge}
                </div>
                <span style="${custStyle}" title="${r.customerName} 様">${custText}</span>
            </div>`;
        });

        if (futureRes.length > 0) {
            // 最後の予約の後ろの空き枠バーも表示
            const afterLastGap = gaps.find(g => g.isAfterLast);
            if (afterLastGap && !panelIsBooked) {
                const afterIdx = gaps.indexOf(afterLastGap);
                const isSelected = afterIdx === selectedGapSlotIndex;
                // 選択中の空き枠の前に調整バッジを表示
                if (isSelected) html += generateIntervalBadgeHTML(intervalMins);
                html += `<div class="gap-slot-bar ${isSelected ? 'selected' : ''}" data-gap-index="${afterIdx}" title="この空き枠を案内目安に設定">
                    <span class="gap-slot-label">🟢 ${formatTime(afterLastGap.startMs)}〜 <span class="gap-slot-badge">以降空き</span></span>
                    <span class="gap-slot-select">${isSelected ? '◀選択中' : '選択'}</span>
                </div>`;
            }

            // 満了中でなければ案内目安を算出・表示
            if (!panelIsBooked) {
                const activeGap = gaps[selectedGapSlotIndex] || afterLastGap;
                // intervalMins はループ前に計算済み
                const baseMs = activeGap ? activeGap.effectiveStartMs : futureRes[futureRes.length - 1].endTime;
                const nextAvailableMs = baseMs + (intervalMins * 60000);
                const freeTimeStr = formatTime(nextAvailableMs);

                currentSuggestedTime = freeTimeStr;
                updateTemplateButtonsWithTime(freeTimeStr);

                // 早めご案内判定: 予約ありだが45分以内に空きがあるケース
                if (isTodayTheme && panelDbCast) {
                    const earlyResult = isEarlyGuidanceTarget(panelDbCast, targetReservations, nowTime);
                    if (earlyResult.isTarget) {
                        const waitMin = Math.max(0, Math.floor((nextAvailableMs - nowTime) / 60000));
                        const badgeText = waitMin <= 0 ? 'すぐOK' : `あと約${waitMin}分`;
                        html += `<button type="button" class="btn-early-guidance" data-cast-name="${workingTargetCast.replace(/"/g, '&quot;')}" data-reason="${earlyResult.reason}" data-time="${freeTimeStr}">🟢 早めご案内 <span class="early-badge">${badgeText}</span></button>`;
                    }
                }

                // 調整バッジは選択中の空き枠バーの前に移動済み
                html += generateIntervalControlsHTML(workingTargetCast, freeTimeStr, true, theme);
                html += otherCastResHtml;

                schedulePanel.innerHTML = html;
                schedulePanel.classList.add('show');
                return;
            } else {
                // 満了中: 案内目安は表示しない
                currentSuggestedTime = null;
                updateTemplateButtonsWithTime(null);
            }
        } else {
             currentSuggestedTime = null;
             updateTemplateButtonsWithTime(null);
             html += `
                <div style="margin-top: 12px; padding: 8px; border-top: 2px solid #10b981; font-weight: bold; color: #047857; text-align: center; background: #d1fae5; border-radius: 4px;">
                    ✨ 現在以降は予約なし
                </div>
            `;
        }
    }

    html += otherCastResHtml;
    schedulePanel.innerHTML = html;
    schedulePanel.classList.add('show');

    // パネル描画完了後、早めご案内ボタンの有無が確定したのでサジェスト＋自動挿入を再適用
    if (prefetchStatus === 'ready' && prefetchedIntent === 'AVAILABILITY') {
        const ctx = getChatHistoryContext();
        if (ctx.customerName) {
            applySuggestionHighlight(ctx.customerName, ctx.customerId || ctx.customerName);
            tryAutoInsert(ctx.customerName, ctx.customerId || ctx.customerName, lastChatHistoryHash);
        }
    }
};

// デバウンス版: 120ms内の連続呼び出しを1回にまとめる
let _updateScheduleTimer = null;
const debouncedUpdateTargetCastScheduleUI = () => {
    clearTimeout(_updateScheduleTimer);
    _updateScheduleTimer = setTimeout(updateTargetCastScheduleUI, 120);
};

const applySuggestionHighlight = async (customerName, customerId) => {
    const btns = document.querySelectorAll('.my-template-btn');
    for (const btn of btns) {
        btn.classList.remove('btn-suggested', 'btn-suggested-warning');

        if (prefetchStatus === 'ready') {
            const title = (btn.getAttribute('data-original-title') || btn.textContent);
            let shouldHighlight = false;
            let hasConflict = false;

            if (prefetchedIntent === 'BOOKED' && title.includes('予約確定')) {
                shouldHighlight = true;
                const newRes = await parseReservationTextWithFallback(prefetchedLines.join('\n'), customerName, customerId);
                if (newRes && await checkDoubleBooking(newRes)) hasConflict = true;
            } else if (prefetchedIntent === 'AVAILABILITY') {
                const isEarlyActive = !!document.querySelector('.btn-early-guidance');
                if (isEarlyActive) {
                    // 早めご案内が有効 → 「早め」を含むボタンをサジェスト
                    if (title.includes('早め') || title.includes('早目')) shouldHighlight = true;
                } else {
                    // 通常 → 最短/案内/空きボタンをサジェスト
                    if (title.includes('最短') || title.includes('案内') || title.includes('空き')) shouldHighlight = true;
                }
            } else if (prefetchedIntent === 'CONFIRM' && (title.includes('確認') || title.includes('到着'))) {
                shouldHighlight = true;
            } else if (prefetchedIntent === 'CANCEL' && (title.includes('キャンセル') || title.includes('また') || title.includes('見送り') || title.includes('やめ'))) {
                shouldHighlight = true;
            }

            if (shouldHighlight) {
                if (hasConflict) btn.classList.add('btn-suggested-warning');
                else btn.classList.add('btn-suggested');
            }
        }
    }

    // AVAILABILITYインテント時: 早めご案内ボタンがあればパルスで注目を促す
    if (prefetchStatus === 'ready' && prefetchedIntent === 'AVAILABILITY') {
        const earlyBtn = document.querySelector('.btn-early-guidance');
        if (earlyBtn) {
            earlyBtn.style.animation = 'none';
            void earlyBtn.offsetWidth; // reflow
            earlyBtn.style.animation = 'earlyGuidancePulse 0.6s ease 2';
        }
    }
};

/**
 * 右下にトースト通知を表示する（自動入力が実行されたとき）
 */
const showAutoInsertToast = () => {
    const existing = document.querySelector('.auto-insert-toast');
    if (existing) existing.remove();

    const toast = document.createElement('div');
    toast.className = 'auto-insert-toast';
    toast.textContent = '✨ AIが返信を下書きしました';
    document.body.appendChild(toast);

    setTimeout(() => { toast.style.opacity = '0'; }, 2500);
    setTimeout(() => { toast.remove(); }, 3100);
};

/**
 * テキストエリアの背景を一瞬フラッシュさせる（自動入力の視覚フィードバック）
 */
const flashTextareaBackground = (textarea) => {
    if (!textarea) return;
    const originalBg = textarea.style.backgroundColor || '';
    const originalTransition = textarea.style.transition || '';

    textarea.style.transition = 'background-color 0.2s ease';
    textarea.style.backgroundColor = '#fef3c7';

    setTimeout(() => {
        textarea.style.transition = 'background-color 1s ease';
        textarea.style.backgroundColor = originalBg;
        setTimeout(() => { textarea.style.transition = originalTransition; }, 1100);
    }, 600);
};

/**
 * 自動入力を試みる（インテント判定 + ガードレール + テキスト挿入）
 * AVAILABILITY / CONFIRM / CANCEL のとき、条件が揃えばサジェストボタンのテキストを自動挿入する
 */
const tryAutoInsert = async (customerName, customerId, currentHash) => {
    // 送信後抑制: 前回送信後の最初のハッシュ変更ではスキップし、そのハッシュを記録する
    if (pendingHashUpdate[customerId]) {
        delete pendingHashUpdate[customerId];
        autoInsertedHashes[customerId] = currentHash;
        console.log(`🚫 送信後抑制: ${customerId} (hash=${currentHash.slice(-6)})`);
        return;
    }

    // 対象インテントでなければスキップ（BOOKED / OTHER は自動入力しない）
    if (!['AVAILABILITY', 'CONFIRM', 'CANCEL'].includes(prefetchedIntent)) return;

    // ガードレール③: 同一顧客・同一ハッシュで既に実行済みならスキップ
    if (autoInsertedHashes[customerId] === currentHash) return;

    const textarea = getLineTextarea();
    if (!textarea) return;

    // ガードレール①: テキストエリアに既に入力がある場合はスキップ
    if ((textarea.value || '').trim().length > 0) return;

    // ガードレール②: テキストエリアにフォーカスが当たっている場合はスキップ
    const activeEl = textarea.getRootNode().activeElement;
    if (activeEl === textarea) return;

    // サジェスト済みの最初のボタンを取得（btn-suggested は既存のハイライトクラス）
    const firstSuggested = document.querySelector('.my-template-btn.btn-suggested');
    if (!firstSuggested) return;

    // テキスト組み立て
    let txt = decodeURIComponent(firstSuggested.getAttribute('data-text') || '');
    if (!txt) return;

    // {名前} 置換
    txt = txt.replace(/{名前}/g, customerName || 'お客様');
    // {キャスト} → 現在話題のキャスト名に置換
    if (currentTargetCast && currentTargetCast !== 'NONE') {
        const { name: castDisplayName } = parseCastName(currentTargetCast);
        txt = txt.replace(/{キャスト}/g, castDisplayName || currentTargetCast);
    }

    // [ ] 内の時間を currentSuggestedTime で置換
    if (currentSuggestedTime && txt.includes('[')) {
        txt = txt.replace(/\[[^\]]*\]/, `[${currentSuggestedTime}]`);
    }

    // 実行済みとして記録（案B: ハッシュが変わったら再度許可）
    autoInsertedHashes[customerId] = currentHash;

    // テキスト挿入
    insertIntoTextarea(txt);

    // 視覚フィードバック
    flashTextareaBackground(textarea);
    showAutoInsertToast();

    console.log(`✨ 自動入力完了: [${prefetchedIntent}] ${customerName} → "${txt.slice(0, 30)}..."`);

    // 未送信フラグをセット（チャット切替時にテキストを消去するために使用）
    autoInsertActive[customerId] = true;

    // 送信 / 手動編集検知: テキストエリアへの入力を監視
    const _watchId = customerId;
    if (autoInsertListeners[_watchId]) {
        textarea.removeEventListener('input', autoInsertListeners[_watchId]);
    }
    const _onInput = () => {
        // ユーザーが何か操作した時点で「未送信挿入中」フラグをクリア
        autoInsertActive[_watchId] = false;
        if ((textarea.value || '').trim().length === 0) {
            // 空になった = 送信 or 手動クリア → 次ハッシュ変更で自動入力を抑制
            textarea.removeEventListener('input', _onInput);
            delete autoInsertListeners[_watchId];
            pendingHashUpdate[_watchId] = true;
            console.log(`📤 送信/クリア検知: ${_watchId} → 次回ハッシュ変更で自動入力抑制`);
        }
    };
    autoInsertListeners[customerId] = _onInput;
    textarea.addEventListener('input', _onInput);
};

/**
 * 「予約確定」ボタン手動クリック時に、BOOKED以外でも部分補完テキストを生成する
 * 不明な項目は「〇〇」のプレースホルダーのまま残す
 */
const buildPartialBookingText = (txt) => {
    const DOW = ['日','月','火','水','木','金','土'];
    const now = new Date();

    // TARGET_DATE → 日付行を生成
    let dateStr = '〇月〇日(〇)';
    if (currentTargetDate === 'TODAY') {
        dateStr = `${now.getMonth()+1}月${now.getDate()}日(${DOW[now.getDay()]})`;
    } else if (currentTargetDate === 'TOMORROW') {
        const tmr = new Date(now);
        tmr.setDate(now.getDate() + 1);
        dateStr = `${tmr.getMonth()+1}月${tmr.getDate()}日(${DOW[tmr.getDay()]})`;
    } else if (currentTargetDate && /^\d{1,2}\/\d{1,2}$/.test(currentTargetDate)) {
        const parts = currentTargetDate.split('/');
        const m = parseInt(parts[0], 10);
        const d = parseInt(parts[1], 10);
        let year = now.getFullYear();
        const candidate = new Date(year, m - 1, d);
        const startOfToday = new Date(now.getFullYear(), now.getMonth(), now.getDate());
        if (candidate < startOfToday) year += 1;
        const resolved = new Date(year, m - 1, d);
        dateStr = `${m}月${d}日(${DOW[resolved.getDay()]})`;
    }

    // 時間行（currentSuggestedTime が取得できていれば使用）
    const timeStr = currentSuggestedTime || '〇:〇〇';

    // キャスト行（指名種別は〇〇のまま）
    let castStr = '〇〇さん 〇〇指名';
    if (currentTargetCast && currentTargetCast !== 'NONE') {
        castStr = `${currentTargetCast}さん 〇〇指名`;
    }

    // テンプレートの ■ 行を順番に部分補完
    const partialLines = [
        `■ ${dateStr}`,
        `■ ${timeStr}`,
        `■ ${castStr}`,
        `■ 〇〇分コース`
    ];
    let lineIdx = 0;
    return txt.replace(/^■.*$/gm, () => {
        return lineIdx < partialLines.length ? partialLines[lineIdx++] : '■ 〇〇';
    });
};

const clearSuggestionsAndState = (keepPanel = false) => {
    document.querySelectorAll('.my-template-btn').forEach(b => b.classList.remove('btn-suggested', 'btn-suggested-warning'));

    if (!keepPanel) {
        prefetchStatus = 'idle'; prefetchedIntent = 'OTHER'; prefetchedLines = [];
        currentTargetCast = null;
        currentTargetDate = 'ANY';
        selectedGapSlotIndex = -1; // 顧客切り替え時に空き枠選択もリセット
        debouncedUpdateTargetCastScheduleUI();
    }
};

const prefetchAIAnalysis = async (customerName, customerId, chatHistory, currentHash) => { // 引数に currentHash を追加
    const [apiKey, model] = await Promise.all([storageGet('GEMINI_API_KEY'), storageGet('GEMINI_MODEL')]);
    if (!apiKey || !model) { showApiKeyMissingBanner(); return; }

    prefetchStatus = 'fetching'; prefetchedIntent = 'OTHER'; prefetchedLines = [];
    document.querySelectorAll('.my-template-btn').forEach(b => b.classList.remove('btn-suggested', 'btn-suggested-warning'));

    try {
        const prompt = await generatePrompt(customerName, chatHistory);
        const { intent, lines, targetCast, targetDate } = await executeAIRequest(prompt, apiKey, model);

        // APIの解析結果をキャッシュに保存（ハッシュ値と紐付け）
        const cacheKeys = Object.keys(aiAnalysisCache);
        if (cacheKeys.length >= AI_CACHE_MAX) delete aiAnalysisCache[cacheKeys[0]];
        aiAnalysisCache[customerId] = {
            hash: currentHash || `${customerId}_${simpleHash(chatHistory)}`,
            intent: intent,
            lines: lines,
            targetCast: targetCast,
            targetDate: targetDate
        };

        if (lastActiveCustomerId !== customerId) {
            return;
        }

        prefetchedIntent = intent; prefetchedLines = lines; prefetchStatus = 'ready';
        currentTargetCast = targetCast;
        currentTargetDate = targetDate;

        if (intent === 'CONFIRM') {
            await processConfirmIntent(customerId, customerName, targetCast);
        }

        await applySuggestionHighlight(customerName, customerId);
        await updateTargetCastScheduleUI();
        // 自動入力を試みる（ガードレールが全て通った場合のみ実行）
        await tryAutoInsert(customerName, customerId, currentHash);
    } catch (err) { prefetchStatus = 'failed'; }
};

const applyPrefetchedData = async (txt, customerName, customerId) => {
    const newRes = await parseReservationTextWithFallback(prefetchedLines.join('\n'), customerName, customerId);
    let conflict = null;
    if (newRes) conflict = await checkDoubleBooking(newRes);

    const insertAction = () => {
        let templateLines = txt.split('\n');
        let replaceIndex = 0;
        for (let i = 0; i < templateLines.length; i++) {
            if (templateLines[i].trim().startsWith('■') && replaceIndex < prefetchedLines.length) {
                templateLines[i] = prefetchedLines[replaceIndex].replace(/^■\s*/, '■　');
                replaceIndex++;
            }
        }
        insertIntoTextarea(templateLines.join('\n'));
        clearSuggestionsAndState(true);
    };

    if (conflict) {
        let msg = '';
        if (conflict.type === 'cast') {
            msg = `${conflict.conflictRes.castName}さんは\n${formatTime(conflict.conflictRes.startTime)}〜${formatTime(conflict.conflictRes.endTime)} に\n${conflict.conflictRes.customerName}様の予約が既に入っています。\n\nそれでもテキストを入力しますか？`;
        } else if (conflict.type === 'customer') {
            msg = `${conflict.conflictRes.customerName}様は\n同時間帯(${formatTime(conflict.conflictRes.startTime)}〜) に\n${conflict.conflictRes.castName}さんの予約が既に入っています。\n\nそれでもテキストを入力しますか？`;
        }
        showCustomConfirm(`⚠️ ダブルブッキング注意`, msg, insertAction);
    } else {
        insertAction();
    }
};

const runAIAnalysisDirectly = async (btnEl, txt, originalTitle) => {
    const [apiKey, model] = await Promise.all([storageGet('GEMINI_API_KEY'), storageGet('GEMINI_MODEL')]);
    const { customerName, customerId, chatHistory } = getChatHistoryContext();

    btnEl.disabled = true; btnEl.classList.add('btn-ai-processing');
    btnEl.style.width = btnEl.offsetWidth + 'px'; btnEl.textContent = "⏳ 解析中...";

    try {
        const prompt = await generatePrompt(customerName, chatHistory);
        const { intent, lines, targetCast } = await executeAIRequest(prompt, apiKey, model);

        if (lastActiveCustomerId !== customerId) return;

        if (intent === 'CONFIRM') await processConfirmIntent(customerId, customerName, targetCast);

        if (intent === 'BOOKED' && lines.length > 0) {
            prefetchedLines = lines;
            await applyPrefetchedData(txt, customerName, customerId);
        } else {
            insertIntoTextarea(txt);
            clearSuggestionsAndState(true);
        }
    } catch (err) {
        insertIntoTextarea(txt);
        clearSuggestionsAndState(true);
    } finally {
        btnEl.disabled = false; btnEl.classList.remove('btn-ai-processing');
        btnEl.style.width = ''; btnEl.textContent = originalTitle;
    }
};


// ==========================================
// 【5】定型文UIとテキスト入力ロジック
// ==========================================

const scrapeTemplates = () => {
    if (isScraping) return;
    isScraping = true;
    setTimeout(async () => {
        const list = document.querySelectorAll('.list-group-item-action');
        if (list.length > 0) {
            let tps = [];
            list.forEach(i => {
                const h = i.querySelector('h5'), p = i.querySelector('p'), s = i.closest('.position-relative')?.querySelector('.la-star');
                if (h && p) tps.push({ title: h.textContent.trim(), text: p.textContent, isFavorite: (s && s.classList.contains('las')) });
            });
            await storageSet('LINE_CUSTOM_TEMPLATES', tps);
            injectTemplateButtons();
        }
        isScraping = false;
    }, 500);
};

const btnColors = [
    { bg: '#eff6ff', border: '#bfdbfe', text: '#1e40af' }, { bg: '#fffbeb', border: '#fde68a', text: '#92400e' },
    { bg: '#ecfdf5', border: '#a7f3d0', text: '#065f46' }, { bg: '#fdf4ff', border: '#fbcfe8', text: '#9d174d' },
    { bg: '#f5f3ff', border: '#ddd6fe', text: '#5b21b6' }, { bg: '#fff1f2', border: '#fecdd3', text: '#be123c' },
    { bg: '#f0fdf4', border: '#bbf7d0', text: '#166534' }, { bg: '#f8fafc', border: '#e2e8f0', text: '#334155' }
];

const getTemplateColor = (title) => {
    let sum = 0; for(let i = 0; i < title.length; i++) sum += title.charCodeAt(i);
    return btnColors[sum % btnColors.length];
};

const injectTemplateButtons = async () => {
    const [saved, order] = await Promise.all([
        storageGet('LINE_CUSTOM_TEMPLATES', []),
        storageGet('LINE_TEMPLATE_ORDER', [])
    ]);

    // await後にrightを取得: SPAナビゲーションで差し替わっても最新のDOMを参照する
    const right = document.querySelector('.bg-white.overflow-y-auto');
    if (!right) return;

    const savedStr = JSON.stringify(saved);
    const orderStr = JSON.stringify(order);

    let zone = document.getElementById('my-sticky-template-zone');
    const zoneConnected = zone && zone.isConnected;
    if (zoneConnected && lastRenderedTemplates === savedStr && lastRenderedOrder === orderStr) return;
    lastRenderedTemplates = savedStr; lastRenderedOrder = orderStr;

    if (!zoneConnected) {
        if (zone) zone.remove(); // DOMから切り離されたzoneを念のため除去
        zone = document.createElement('div'); zone.id = 'my-sticky-template-zone';
        zone.style.cssText = 'position: sticky; bottom: 0; background: #ffffff; z-index: 100; border-top: 1px solid #e0e0e0; padding: 15px;';
        right.appendChild(zone);
    }

    let favs = saved.filter(t => t.isFavorite);
    if (order && order.length > 0) {
        favs.sort((a,b) => (order.indexOf(a.title) === -1 ? 999 : order.indexOf(a.title)) - (order.indexOf(b.title) === -1 ? 999 : order.indexOf(b.title)));
    }

    zone.innerHTML = `
        <div id="target-cast-schedule-panel"></div>

        <div id="management-btn-container" style="position: absolute; top: -38px; right: 15px; display: flex; gap: 8px; opacity: 0.2; transition: opacity 0.3s ease; z-index: 101;">
            <button type="button" id="btn-show-casts" class="config-btn" style="padding: 4px 12px; font-size: 11px; background: rgba(255,255,255,0.9); color: #db2777; border: 1px solid #fbcfe8; border-radius: 12px; white-space: nowrap; font-weight: bold; cursor: pointer; transition: all 0.2s; box-shadow: 0 2px 4px rgba(0,0,0,0.05);">👩 キャスト一覧</button>
            <button type="button" id="btn-show-reservations" class="config-btn" style="padding: 4px 12px; font-size: 11px; background: rgba(255,255,255,0.9); color: #7c3aed; border: 1px solid #ddd6fe; border-radius: 12px; white-space: nowrap; font-weight: bold; cursor: pointer; transition: all 0.2s; box-shadow: 0 2px 4px rgba(0,0,0,0.05);">📅 予約状況</button>
            <button type="button" id="btn-show-walkin" class="config-btn" style="padding: 4px 12px; font-size: 11px; background: rgba(255,255,255,0.9); color: #6d28d9; border: 1px solid #c4b5fd; border-radius: 12px; white-space: nowrap; font-weight: bold; cursor: pointer; transition: all 0.2s; box-shadow: 0 2px 4px rgba(0,0,0,0.05);">📋 代済み入力</button>
        </div>

        <div style="display: flex; align-items: center; justify-content: flex-start; margin-bottom: 8px; width: 100%;">
            <h6 class="text-muted mb-0" style="font-size:12px;font-weight:bold; white-space: nowrap;">⚡ 1クリック定型文</h6>
        </div>

        <div class="d-flex flex-wrap my-button-container">
        ${favs.map(t => {
            const c = getTemplateColor(t.title);
            return `<button type="button" class="my-template-btn" style="background-color:${c.bg}; border-color:${c.border}; color:${c.text};" data-text="${encodeURIComponent(t.text)}" data-original-title="${t.title}">${t.title}</button>`;
        }).join('')}
    </div>`;

    const containerEl = document.getElementById('management-btn-container');
    if (containerEl) {
        containerEl.onmouseover = () => { containerEl.style.opacity = '1'; };
        containerEl.onmouseout = () => { containerEl.style.opacity = '0.2'; };
    }

    const castBtn = document.getElementById('btn-show-casts');
    const resBtn = document.getElementById('btn-show-reservations');

    if (castBtn && resBtn) {
        castBtn.onmouseover = () => { castBtn.style.background = '#fdf2f8'; castBtn.style.borderColor = '#db2777'; };
        castBtn.onmouseout = () => { castBtn.style.background = 'rgba(255,255,255,0.9)'; castBtn.style.borderColor = '#fbcfe8'; };
        resBtn.onmouseover = () => { resBtn.style.background = '#f5f3ff'; resBtn.style.borderColor = '#7c3aed'; };
        resBtn.onmouseout = () => { resBtn.style.background = 'rgba(255,255,255,0.9)'; resBtn.style.borderColor = '#ddd6fe'; };

        castBtn.onclick = showCastManagerModal;
        resBtn.onclick = showReservationsModal;
    }

    const walkinBtn = document.getElementById('btn-show-walkin');
    if (walkinBtn) {
        walkinBtn.onmouseover = () => { walkinBtn.style.background = '#f5f3ff'; walkinBtn.style.borderColor = '#6d28d9'; };
        walkinBtn.onmouseout = () => { walkinBtn.style.background = 'rgba(255,255,255,0.9)'; walkinBtn.style.borderColor = '#c4b5fd'; };
        walkinBtn.onclick = showWalkinModal;
    }

    debouncedUpdateTargetCastScheduleUI();

    zone.onclick = async (e) => {
        const toggleBtn = e.target.closest('.target-status-toggle');
        const intBtn = e.target.closest('.interval-btn');
        const gapSlot = e.target.closest('.gap-slot-bar');
        const row = e.target.closest('.target-schedule-row');

        // 早めご案内ボタン
        const earlyBtn = e.target.closest('.btn-early-guidance');
        if (earlyBtn) {
            e.stopPropagation();
            const castName = earlyBtn.getAttribute('data-cast-name') || '';
            const reason = earlyBtn.getAttribute('data-reason') || '';
            const sugTime = earlyBtn.getAttribute('data-time') || '';
            const currentContext = getChatHistoryContext();
            const customerName = currentContext.customerName || 'お客様';

            let earlyText = '';
            if (reason === 'no_reservations') {
                earlyText = `${customerName}様、お待たせいたしました！\n${castName}ただいまご案内可能でございます✨\nご来店お待ちしております🙇‍♀️`;
            } else {
                earlyText = `${customerName}様、お待たせいたしました！\n${castName}${sugTime}頃〜ご案内可能でございます✨\n少し早めにご案内できそうです🙇‍♀️`;
            }
            insertIntoTextarea(earlyText);
            return;
        }

        // 満了トグル（キャスト予約パネル）
        if (e.target.closest('.cast-booked-panel-toggle')) {
            e.stopPropagation();
            const btn = e.target.closest('.cast-booked-panel-toggle');
            const castNo  = btn.getAttribute('data-cast-no');
            const isBooked = btn.getAttribute('data-is-booked') === 'true';
            let allCasts = await storageGet('LINE_CASTS', []);
            const targetC = allCasts.find(c => c.no === castNo);
            if (targetC) {
                targetC.isFullyBooked     = !isBooked;
                targetC.isFullyBookedDate = !isBooked ? getTodayString() : null;
                await storageSet('LINE_CASTS', allCasts);
                debouncedUpdateTargetCastScheduleUI();
                // 予約モーダルが開いていれば連動再描画
                const resModal = document.querySelector('.res-modal-overlay');
                if (resModal?.__renderContent) resModal.__renderContent();
            }
            return;
        }

        // 空き枠バーのクリック → その枠を案内目安として選択
        if (gapSlot) {
            e.stopPropagation();
            const newIdx = parseInt(gapSlot.getAttribute('data-gap-index'), 10);
            if (!isNaN(newIdx)) {
                selectedGapSlotIndex = newIdx;
                // インターバル（+5/-5の調整値）もリセットして枠の先頭時刻に戻す
                const castName = gapSlot.closest('#target-cast-schedule-panel')?.querySelector('.interval-btn')?.getAttribute('data-cast');
                if (castName) await updateCastInterval(castName, 0, true);
                debouncedUpdateTargetCastScheduleUI();
            }
            return;
        }

        if (toggleBtn) {
            e.stopPropagation();
            const id = toggleBtn.getAttribute('data-id');
            const currentStatus = toggleBtn.getAttribute('data-confirmed') === 'true';
            let saved = await storageGet('LINE_RESERVATIONS', []);
            let target = saved.find(r => r.id === id);
            if (target) {
                target.isConfirmed = !currentStatus;
                await storageSet('LINE_RESERVATIONS', saved);
                debouncedUpdateTargetCastScheduleUI();
            }
        }
        else if (intBtn) {
            e.stopPropagation();
            const castName = intBtn.getAttribute('data-cast');
            if (intBtn.classList.contains('add')) {
                await updateCastInterval(castName, 5);
            } else if (intBtn.classList.contains('sub')) {
                await updateCastInterval(castName, -5);
            } else if (intBtn.classList.contains('reset')) {
                await updateCastInterval(castName, 0, true);
            }
            debouncedUpdateTargetCastScheduleUI();
            const resModal = document.querySelector('.res-modal-overlay');
            if (resModal && typeof resModal.__renderContent === 'function') resModal.__renderContent();
        }
        else if (row) {
            const customerName = row.getAttribute('data-customer');
            const customerId   = row.getAttribute('data-customer-id');
            const chatHref     = row.getAttribute('data-chat-href') || null;
            if (customerName) {
                navigateToChat(customerName, customerId, chatHref);
            }
        }
    };

    // 予約確定の実処理（※チェック後にも呼ばれるため関数化）
    const _executeBookingFlow = async (btnEl, txt, originalTitle, currentCustomerName, currentCustomerId) => {
        const [apiKey, model] = await Promise.all([storageGet('GEMINI_API_KEY'), storageGet('GEMINI_MODEL')]);
        if (!apiKey || !model) {
            showApiKeyMissingBanner();
            showAiErrorToast('⚠️ AIキーが未設定です。左下の⚙️から設定してください');
            insertIntoTextarea(txt);
            clearSuggestionsAndState(true);
            return;
        }

        if (prefetchStatus === 'ready' && prefetchedIntent === 'BOOKED' && prefetchedLines.length > 0) {
            await applyPrefetchedData(txt, currentCustomerName, currentCustomerId);
            return;
        }
        else if (prefetchStatus === 'fetching') {
            btnEl.disabled = true; btnEl.classList.add('btn-ai-processing'); btnEl.style.width = btnEl.offsetWidth + 'px'; btnEl.textContent = "⏳ 先読み待機中...";
            const waitIv = setInterval(async () => {
                if (prefetchStatus === 'ready') {
                    clearInterval(waitIv);
                    if (prefetchedIntent === 'BOOKED' && prefetchedLines.length > 0) {
                        await applyPrefetchedData(txt, currentCustomerName, currentCustomerId);
                    } else {
                        insertIntoTextarea(buildPartialBookingText(txt));
                        clearSuggestionsAndState(true);
                    }
                    resetBtn();
                } else if (prefetchStatus === 'failed' || prefetchStatus === 'idle') {
                    clearInterval(waitIv); runAIAnalysisDirectly(btnEl, txt, originalTitle);
                }
            }, 500);
            const resetBtn = () => { btnEl.disabled = false; btnEl.classList.remove('btn-ai-processing'); btnEl.style.width = ''; btnEl.textContent = originalTitle; };
            return;
        }
        if (prefetchStatus === 'ready' && prefetchedIntent !== 'BOOKED') {
            insertIntoTextarea(buildPartialBookingText(txt));
            clearSuggestionsAndState(true);
            return;
        }
        runAIAnalysisDirectly(btnEl, txt, originalTitle);
    };

    const container = zone.querySelector('.my-button-container');
    const { customerName, customerId } = getChatHistoryContext();

    zone.querySelectorAll('.my-template-btn').forEach(btn => {
        btn.setAttribute('draggable', true);

        btn.onclick = async (e) => {
            e.preventDefault();
            const btnEl = e.target.closest('.my-template-btn');
            if (!btnEl) return;
            if (btnEl.classList.contains('btn-ai-processing')) return;

            const originalTitle = btnEl.getAttribute('data-original-title');

            let txt = decodeURIComponent(btnEl.getAttribute('data-text'));
            const currentContext = getChatHistoryContext();
            const currentCustomerName = currentContext.customerName || "お客様";
            const currentCustomerId = currentContext.customerId || currentCustomerName;
            txt = txt.replace(/{名前}/g, currentCustomerName);
            // {キャスト} → 現在話題のキャスト名に置換
            if (currentTargetCast && currentTargetCast !== 'NONE') {
                const { name: castDisplayName } = parseCastName(currentTargetCast);
                txt = txt.replace(/{キャスト}/g, castDisplayName || currentTargetCast);
            }

            const suggestedTime = btnEl.getAttribute('data-suggested-time');
            if (suggestedTime && (originalTitle.includes('最短') || originalTitle.includes('案内'))) {
                txt = txt.replace(/\[[^\]]*\]/, `[${suggestedTime}]`);
            }

            if (btnEl.classList.contains('btn-ai-limited')) {
                insertIntoTextarea(txt);
                clearSuggestionsAndState(true);
                return;
            }

            if (originalTitle.includes('予約確定')) {
                // ※マーク顧客アラート: 予約確定時に※付き顧客なら確認ダイアログ
                if (isCautionCustomer()) {
                    const proceedWithBooking = async () => {
                        await _executeBookingFlow(btnEl, txt, originalTitle, currentCustomerName, currentCustomerId);
                    };
                    showCustomConfirm(
                        '⚠️ 注意顧客',
                        'この顧客には注意事項（※マーク）があります。\n予約を確定しますか？',
                        proceedWithBooking,
                        '確定する'
                    );
                    return;
                }
                await _executeBookingFlow(btnEl, txt, originalTitle, currentCustomerName, currentCustomerId);
            } else {
                insertIntoTextarea(txt);
                clearSuggestionsAndState(true);
            }
        };

        btn.ondragstart = function() { this.classList.add('dragging'); };
        btn.ondragend = async function() {
            this.classList.remove('dragging');
            const ord = Array.from(container.querySelectorAll('.my-template-btn')).map(b => b.getAttribute('data-original-title'));
            await storageSet('LINE_TEMPLATE_ORDER', ord);
            lastRenderedOrder = JSON.stringify(ord);
        };
        btn.ondragover = e => e.preventDefault();
        btn.ondrop = function() {
            const drg = document.querySelector('.dragging');
            if (drg && drg !== this) {
                const bs = Array.from(container.querySelectorAll('.my-template-btn'));
                if (bs.indexOf(drg) < bs.indexOf(this)) this.after(drg); else this.before(drg);
            }
        };
    });

    // ループ外で1回だけ呼ぶ（内部で全ボタンを走査するため、ループ内は O(n²) になる）
    applySuggestionHighlight(customerName, customerId);
};

const insertIntoTextarea = (text) => {
    const textarea = getLineTextarea();
    if (textarea) {
        let selStart = -1;
        let selEnd = -1;
        const match = text.match(/\[([^\]]*)\]/);

        if (match) {
            selStart = match.index;
            selEnd = match.index + match[1].length;
            text = text.replace(/\[([^\]]*)\]/, '$1');
        }

        const hostEl = document.querySelector('textarea-ex#editor');
        const setter = Object.getOwnPropertyDescriptor(window.HTMLTextAreaElement.prototype, "value").set;
        setter.call(textarea, ''); textarea.dispatchEvent(new Event('input', { bubbles: true, composed: true }));
        setter.call(textarea, text);
        textarea.dispatchEvent(new Event('input', { bubbles: true, composed: true }));
        textarea.dispatchEvent(new Event('change', { bubbles: true, composed: true }));
        if (hostEl) { hostEl.value = text; hostEl.dispatchEvent(new Event('input', { bubbles: true, composed: true })); }

        // LINE のフレームワーク描画完了を待ってからフォーカス＆選択範囲を設定
        setTimeout(() => {
            if (hostEl) hostEl.focus();
            textarea.focus();
            if (selStart !== -1 && selEnd !== -1) {
                textarea.setSelectionRange(selStart, selEnd);
            } else {
                textarea.setSelectionRange(text.length, text.length);
            }
            textarea.scrollTop = 0;
        }, 200);
    }
};


// ==========================================
// 【6】DOM監視・イベントリスナー（自動化機能）
// ==========================================

const closePreview = () => {
    const modal = document.querySelector('.my-preview-modal');
    if (modal) {
        modal.classList.add('preview-closing');
        setTimeout(() => {
            const btn = Array.from(modal.querySelectorAll('button')).find(b => b.textContent.trim() === '閉じる') || modal.querySelector('button.close');
            if (btn) btn.click();
        }, 250);
    }
};

// プレビューモーダルをマウス位置に合わせて配置（開いた後は固定）
const applyPreviewModalPosition = () => {
    const content = document.querySelector('.my-preview-modal .modal-content');
    if (!content) return;
    const MODAL_W = 375; // 360px + 少し余白
    const OFFSET_X = 60; // マウスから右に60px
    const OFFSET_Y = -90; // カーソルより少し上に
    const vw = window.innerWidth;
    const vh = window.innerHeight;
    let left = lastMouseX + OFFSET_X;
    let top = lastMouseY + OFFSET_Y;
    // ビューポート境界クランプ
    if (left + MODAL_W + 10 > vw) left = vw - MODAL_W - 10;
    if (left < 10) left = 10;
    if (top < 10) top = 10;
    if (top > vh - 120) top = vh - 120;
    content.style.setProperty('bottom', 'unset', 'important');
    content.style.setProperty('right', 'unset', 'important');
    content.style.setProperty('left', `${left}px`, 'important');
    content.style.setProperty('top', `${top}px`, 'important');
};

const handlePreviewAutomation = (row) => {
    activeChatRow = row;
    currentProcessId++;
    const pid = currentProcessId;

    const open = () => {
        if (pid !== currentProcessId) return;
        const btn = row.querySelector('.la-ellipsis-vertical')?.closest('a, button');
        if (btn) {
            document.body.classList.add('is-automating-preview');
            btn.click();

            // プレビューボタン探索の待機時間を延長し、LINEの描画と競合させない (100ms -> 250ms)
            setTimeout(() => {
                const previewBtn = Array.from(document.querySelectorAll('a, button')).find(el => el.textContent.trim() === '受信メッセージのプレビュー' && el.offsetParent !== null);
                if (previewBtn) {
                    previewBtn.click();
                    const lastTextRaw = row.querySelector('.text-muted.small.text-truncate')?.textContent.trim() || "";
                    // XSS防止: HTMLタグをエスケープした上で改行を<br>に変換
                    const lastText = lastTextRaw.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/\n/g, '<br>');

                    let cnt = 0;
                    const iv = setInterval(() => {
                        cnt++;
                        const body = document.querySelector('.my-preview-modal .modal-body');
                        if (pid !== currentProcessId || cnt > 30 || !body) {
                            clearInterval(iv); document.body.classList.remove('is-automating-preview'); return;
                        }

                        if (body.textContent.includes('未読メッセージはありません')) {
                            const target = Array.from(body.querySelectorAll('div')).find(d => d.textContent.trim() === '未読メッセージはありません');
                            if (target) {
                                target.innerHTML = `<div style="padding:15px;background:#f0f4f8;border-radius:8px;color:#333;font-size:14px;text-align:left;"><b style="color:#666;font-size:12px;display:block;margin-bottom:5px;">最新メッセージ(既読)</b>${lastText}</div>`;
                                target.classList.remove('h-fix-200');
                                clearInterval(iv); document.body.classList.remove('is-automating-preview');
                                applyPreviewModalPosition();
                            }
                        } else if (body.querySelector('.avatars')) {
                            clearInterval(iv); document.body.classList.remove('is-automating-preview');
                            applyPreviewModalPosition();
                        }
                    }, 20);
                } else {
                    document.body.classList.remove('is-automating-preview');
                }
            }, 250); // <- 100から250に変更
        }
    };

    if (document.querySelector('.my-preview-modal')) {
        closePreview();
        let c = 0; const ci = setInterval(() => {
            c++; if (pid !== currentProcessId) clearInterval(ci);
            if (!document.querySelector('.my-preview-modal') || c > 15) { clearInterval(ci); setTimeout(open, 100); } // 50から100に変更
        }, 20);
    } else {
        setTimeout(open, 250); // 150から250に変更
    }
};


// ==========================================
// 【6.5】チャット履歴の変更検知 (イベント駆動)
// ==========================================

/** キャッシュからAI解析結果を復元する（重複排除ヘルパー） */
const restoreFromCache = (cached, customerName, customerId, currentHash) => {
    prefetchedIntent = cached.intent;
    prefetchedLines = cached.lines;
    currentTargetCast = cached.targetCast;
    currentTargetDate = cached.targetDate;
    prefetchStatus = 'ready';
    lastChatHistoryHash = currentHash;
    applySuggestionHighlight(customerName, customerId);
    debouncedUpdateTargetCastScheduleUI();
    tryAutoInsert(customerName, customerId, currentHash);
};

const checkChatHistoryUpdates = () => {
    const { customerName, customerId, chatHistory, isResolved } = getChatHistoryContext();
    if (!customerName) return;

    // チャット内容ベースの簡易ハッシュで正確なキャッシュ判定
    const currentHash = `${customerId}_${simpleHash(chatHistory)}`;

    // 顧客切り替え時にキャッシュがあれば即座にUI復元（APIスキップ）
    if (lastActiveCustomerId !== customerId) {
        clearSuggestionsAndState(false);
        lastActiveCustomerId = customerId;

        // チャット切替時にメッセージエリアを一番下にスムーズスクロール
        setTimeout(() => { scrollChatToBottom('smooth'); setupTextareaResizeObserver(); }, 300);

        // チャット切替: 戻ってきた先の顧客に未送信の自動入力テキストがあれば消去
        // この時点でLINEはtextareaを復元済みなので確実にクリアできる
        if (autoInsertActive[customerId]) {
            autoInsertActive[customerId] = false;
            // リスナーを除去（pendingHashUpdate が誤セットされないように）
            if (autoInsertListeners[customerId]) {
                const _ta = getLineTextarea();
                if (_ta) _ta.removeEventListener('input', autoInsertListeners[customerId]);
                delete autoInsertListeners[customerId];
            }
            // 少し待ってからクリア（LINEのReactがtextarea復元を完了するのを確実に待つ）
            setTimeout(() => {
                const _ta = getLineTextarea();
                if (_ta && (_ta.value || '').trim().length > 0) {
                    const setter = Object.getOwnPropertyDescriptor(window.HTMLTextAreaElement.prototype, 'value').set;
                    setter.call(_ta, '');
                    _ta.dispatchEvent(new Event('input', { bubbles: true, composed: true }));
                    _ta.dispatchEvent(new Event('change', { bubbles: true, composed: true }));
                    const _host = document.querySelector('textarea-ex#editor');
                    if (_host) { _host.value = ''; _host.dispatchEvent(new Event('input', { bubbles: true, composed: true })); }
                    console.log(`🧹 チャット復帰: ${customerId} の未送信テキストを消去`);
                }
            }, 200);
        }

        // 対応済みチャットに切り替えた時、テキストが残っていたら無条件でクリア
        if (isResolved) {
            setTimeout(() => {
                const _ta = getLineTextarea();
                if (_ta && (_ta.value || '').trim().length > 0) {
                    const setter = Object.getOwnPropertyDescriptor(window.HTMLTextAreaElement.prototype, 'value').set;
                    setter.call(_ta, '');
                    _ta.dispatchEvent(new Event('input', { bubbles: true, composed: true }));
                    _ta.dispatchEvent(new Event('change', { bubbles: true, composed: true }));
                    const _host = document.querySelector('textarea-ex#editor');
                    if (_host) { _host.value = ''; _host.dispatchEvent(new Event('input', { bubbles: true, composed: true })); }
                    console.log(`🧹 対応済みチャットへ切替: テキストエリアをクリア (${customerId})`);
                }
            }, 300);
        }

        if (aiAnalysisCache[customerId] && aiAnalysisCache[customerId].hash === currentHash) {
            restoreFromCache(aiAnalysisCache[customerId], customerName, customerId, currentHash);
            console.log(`⚡ キャッシュから即時復元: ${customerId}`);
            return;
        }
    }

    if (isResolved && lastResolvedStatusMap[customerId] === false) {
        saveReservationFromHistory(customerName, customerId, chatHistory, false, 'isResolved');
    }
    lastResolvedStatusMap[customerId] = isResolved;

    if (isResolved) {
        if (prefetchStatus !== 'idle') { clearSuggestionsAndState(false); lastChatHistoryHash = ""; }
        return;
    }

    // キャッシュが存在し、チャット内容が前回から変化していない場合
    if (aiAnalysisCache[customerId] && aiAnalysisCache[customerId].hash === currentHash) {
        if (lastChatHistoryHash !== currentHash) {
            restoreFromCache(aiAnalysisCache[customerId], customerName, customerId, currentHash);
            console.log(`⚡ キャッシュヒット（同一顧客・内容未変更）: ${customerId}`);
        }
        return;
    }

    // キャッシュがない、またはチャット内容が更新されている場合 → API呼び出し
    if (lastChatHistoryHash !== currentHash) {
        lastChatHistoryHash = currentHash;

        if (!syncRunning) saveReservationFromHistory(customerName, customerId, chatHistory, false, 'hashChange');

        clearTimeout(prefetchTimer);
        // prefetchタイマーを1000ms→300msに短縮
        prefetchTimer = setTimeout(() => { prefetchAIAnalysis(customerName, customerId, chatHistory, currentHash); }, 300);
    }
};

const debouncedCheckChatHistory = () => {
    clearTimeout(chatHistoryCheckTimer);
    chatHistoryCheckTimer = setTimeout(checkChatHistoryUpdates, 500);
};

const observer = new MutationObserver(() => {
    if (!_instanceActive) return; // 旧インスタンスは何もしない
    observer.disconnect();

    injectStyles();
    createConfigPanel();
    createChatZoomControl();
    setupSidebarResizer();

    // アカウント切替検出 → 背景テーマ適用 & カラーピッカー再描画
    const _curAccId = getAccountId();
    if (_curAccId !== _lastAccountId) {
        _lastAccountId = _curAccId;
        applyAccountBgTint();
        initAccountColorPicker();
    }

    const modals = document.querySelectorAll('.modal, div[role="dialog"]');
    let isFound = false;
    modals.forEach(m => {
        const t = m.querySelector('h5, .modal-title, .mb-0');
        if (t && t.textContent.trim() === '受信メッセージのプレビュー') {
            if (document.body.classList.contains('is-automating-preview') || m.classList.contains('my-preview-modal')) {
                // 拡張機能のプレビューモーダル（自動化中 or 表示済み）→ 活かす
                isFound = true;
                m.classList.add('my-preview-modal');
                return;
            }
            // 手動で意図せず開いた場合 → 即閉じる
            m.style.setProperty('display', 'none', 'important');
            setTimeout(() => {
                const btn = m.querySelector('button[data-dismiss="modal"], .btn-close, .modal-header .close, [aria-label="閉じる"]');
                if (btn) { m.style.removeProperty('display'); btn.click(); }
            }, 100);
            return;
        }
        if (t && t.textContent.trim() === 'コンテンツを選択') scrapeTemplates();
    });

    const bds = document.querySelectorAll('.modal-backdrop, .v-modal, div[class*="backdrop"]');
    if (isFound) {
        document.body.classList.add('my-preview-body');
        bds.forEach(b => b.classList.add('my-preview-backdrop'));
    } else {
        document.body.classList.remove('my-preview-body');
        bds.forEach(b => b.classList.remove('my-preview-backdrop'));
    }

    injectTemplateButtons();
    applyChatZoom();
    highlightCautionUsers();
    debouncedCheckChatHistory();

    observer.observe(document.body, { childList: true, subtree: true });
});


// ==========================================
// 【6.7】予約データ同期機能
// ==========================================

// 同期中ローディングオーバーレイを表示・更新
const showSyncOverlay = (msg = '予約データを同期中...') => {
    const existing = document.getElementById('sync-loading-overlay');
    if (existing) { const el = existing.querySelector('#sync-msg'); if (el) el.textContent = msg; return; }
    const div = document.createElement('div');
    div.id = 'sync-loading-overlay';
    div.style.cssText = 'position:fixed;top:0;left:0;width:100vw;height:100vh;background:rgba(0,0,0,0.55);z-index:999999999;display:flex;align-items:center;justify-content:center;flex-direction:column;gap:14px;';
    div.innerHTML = `
        <div style="width:44px;height:44px;border:4px solid rgba(255,255,255,0.3);border-top-color:#fff;border-radius:50%;animation:syncSpin 0.8s linear infinite;"></div>
        <div id="sync-msg" style="color:#fff;font-size:15px;font-weight:500;text-shadow:0 1px 3px rgba(0,0,0,0.4);">${msg}</div>
        <button id="sync-abort-btn" style="padding:5px 16px;border-radius:6px;border:1px solid rgba(255,255,255,0.5);background:transparent;color:rgba(255,255,255,0.8);cursor:pointer;font-size:12px;">キャンセル</button>
    `;
    if (!document.getElementById('sync-spin-style')) {
        const s = document.createElement('style');
        s.id = 'sync-spin-style';
        s.textContent = '@keyframes syncSpin { to { transform: rotate(360deg); } }';
        document.head.appendChild(s);
    }
    document.body.appendChild(div);
    div.querySelector('#sync-abort-btn').addEventListener('click', () => { syncAbortFlag = true; });
};

const updateSyncOverlayMsg = (msg) => {
    const el = document.getElementById('sync-msg');
    if (el) el.textContent = msg;
};

const hideSyncOverlay = () => {
    const el = document.getElementById('sync-loading-overlay');
    if (el) el.remove();
};

// 同期完了トーストを表示
const showSyncCompleteToast = (newCount) => {
    const existing = document.querySelector('.sync-complete-toast');
    if (existing) existing.remove();
    const toast = document.createElement('div');
    toast.className = 'sync-complete-toast';
    toast.style.cssText = 'position:fixed;top:20px;right:20px;z-index:9999999;background:#059669;color:#fff;padding:10px 16px;border-radius:10px;font-size:13px;font-weight:500;box-shadow:0 4px 16px rgba(0,0,0,0.25);opacity:1;transition:opacity 0.6s ease;pointer-events:none;max-width:300px;';
    toast.textContent = `✅ 同期完了: 新規${newCount}件取得`;
    document.body.appendChild(toast);
    setTimeout(() => { toast.style.opacity = '0'; }, 3000);
    setTimeout(() => { toast.remove(); }, 3700);
};

// チャット行のタイムスタンプが3日以上前かどうかを判定
const isChatRowTooOld = (row) => {
    const dayNames = ['日','月','火','水','木','金','土'];
    // タイムスタンプ候補要素を探す（.text-truncateはメッセージ本文なので除外）
    const candidates = row.querySelectorAll('.text-muted, .text-muted.small, time');
    let timestampText = null;
    for (const el of candidates) {
        if (el.closest('.text-truncate')) continue;
        const txt = el.textContent.trim();
        if (!txt) continue;
        // "水曜日" のような全称形も認識する
        const shortDay = dayNames.find(d => txt === d || txt === d + '曜日');
        if (/^\d{1,2}:\d{2}$/.test(txt) || /^\d{1,2}\/\d{1,2}$/.test(txt) ||
            txt === '昨日' || shortDay) {
            timestampText = txt;
            break;
        }
    }
    if (!timestampText) return false;
    const now = new Date();
    // "M/D" 形式 → 日付として比較
    const dateMatch = timestampText.match(/^(\d{1,2})\/(\d{1,2})$/);
    if (dateMatch) {
        const month = parseInt(dateMatch[1], 10) - 1;
        const day = parseInt(dateMatch[2], 10);
        let d = new Date(now.getFullYear(), month, day);
        if (d > now) d = new Date(now.getFullYear() - 1, month, day);
        const diffDays = (now.getTime() - d.getTime()) / (24 * 3600 * 1000);
        return diffDays > 3;
    }
    // 曜日名（"水" または "水曜日" 両形式対応）→ 今週の同曜日との差を計算
    const shortDayForCalc = dayNames.find(d => timestampText === d || timestampText === d + '曜日');
    const dayIdx = shortDayForCalc ? dayNames.indexOf(shortDayForCalc) : -1;
    if (dayIdx >= 0) {
        const todayDay = now.getDay();
        let diff = todayDay - dayIdx;
        if (diff <= 0) diff += 7;
        return diff > 3;
    }
    // "昨日" や HH:MM → 古くない
    return false;
};

// チャット行をクリックして履歴が読み込まれるのを待つ
const clickChatRowAndWait = (row) => {
    return new Promise((resolve) => {
        // クリック前に開いているメニューやドロップダウンをすべて閉じる
        document.dispatchEvent(new KeyboardEvent('keydown', { key: 'Escape', bubbles: true, cancelable: true }));
        document.dispatchEvent(new KeyboardEvent('keyup',  { key: 'Escape', bubbles: true, cancelable: true }));
        // LINE側の既存ホバーメニュー状態をリセット
        document.body.classList.remove('is-automating-preview');

        // ナビゲーション用<a>を特定（.la-ellipsis-verticalを含む可能性があるため:has除外しつつ最初の<a>を使用）
        const clickTarget = row.tagName.toLowerCase() === 'a' ? row : (row.querySelector('a') || row);
        // テキスト要素（顧客名など）も候補に
        const nameEl = row.querySelector('.font-weight-bold, h5, .text-truncate, .chat-list-name') || clickTarget;
        const prevHash = simpleHash(getChatHistoryContext().chatHistory || '');

        // .click()を使用（dispatchEventよりSPAルーターへの伝達が確実）
        nameEl.click();
        if (clickTarget !== nameEl) clickTarget.click();

        // チャット内容が変わるか最大1500msで完了とみなす
        let waited = 0;
        const check = setInterval(() => {
            waited += 100;
            const newHash = simpleHash(getChatHistoryContext().chatHistory || '');
            if (newHash !== prevHash || waited >= 1500) {
                clearInterval(check);
                resolve();
            }
        }, 100);
    });
};


// メイン同期処理（常に全件スキャン。重複防止は saveReservationFromHistory の isAlreadySaved に委ねる）
const runChatSync = async () => {
    if (!_instanceActive) return; // 旧インスタンスは実行しない
    if (syncRunning) return;
    syncRunning = true;
    syncAbortFlag = false;

    // 実行前の現在チャット状態を記憶
    const originalActiveRow = document.querySelector('.list-group-item-chat.active, .list-group-item-action.active, .list-group-item.active');
    const countBefore = (await storageGet('LINE_RESERVATIONS', [])).length;

    showSyncOverlay('予約データを同期中...');

    try {
        const processedRows = new Set(); // DOM要素の参照で重複処理を防止
        let processedCount = 0;
        let scrollAttempts = 0;
        const MAX_SCROLL_ATTEMPTS = 30; // 無限ループ防止

        // スクロールして遅延読み込みされるチャット行を順次処理するループ
        while (scrollAttempts < MAX_SCROLL_ATTEMPTS && !syncAbortFlag) {
            // 毎回DOMを再取得（スクロールで新しい行が追加されるため）
            const allRows = Array.from(document.querySelectorAll('.list-group-item-chat, .list-group-item-action'));
            const newRows = allRows.filter(r => !processedRows.has(r));

            if (newRows.length === 0) {
                console.log('🔄 同期: 新しい行がないため終了');
                break;
            }

            let hitOldRow = false;

            for (const row of newRows) {
                if (syncAbortFlag) break;
                processedRows.add(row);

                // 古すぎる行はスキップ（3日超）→ 以降も古いので打ち切り
                if (isChatRowTooOld(row)) {
                    console.log(`🔄 同期: タイムスタンプが古いため打ち切り（処理済み ${processedCount} 件）`);
                    hitOldRow = true;
                    break;
                }

                processedCount++;
                updateSyncOverlayMsg(`予約データを同期中... (${processedCount} 件目)`);

                await clickChatRowAndWait(row);
                if (syncAbortFlag) break;

                // チャット切替後、LINEがメッセージを描画するまで追加待機
                await new Promise(r => setTimeout(r, 1000));

                // クリック後のURLを取得（チャット行の<a>はドロップダウン用で固有URLを持たないため）
                const _chatUrl = window.location.href;

                // 履歴から予約を抽出・保存
                const { customerName, customerId, chatHistory } = getChatHistoryContext();
                console.log(`🔄 [同期] ${processedCount}件目 → ${customerName} (url: ${_chatUrl})`);
                if (customerName && chatHistory) {
                    await saveReservationFromHistory(customerName, customerId, chatHistory, true, 'sync', _chatUrl);
                }

                // LINEのUIを安定させるため少し待機
                await new Promise(r => setTimeout(r, 400));
            }

            // 古い行に到達した → これ以上スクロールしても3日超の行しかない
            if (hitOldRow || syncAbortFlag) break;

            // 最後の行までスクロールして追加行の遅延読み込みをトリガー
            const lastRow = allRows[allRows.length - 1];
            if (lastRow) {
                lastRow.scrollIntoView({ block: 'end', behavior: 'smooth' });
                await new Promise(r => setTimeout(r, 800)); // 遅延読み込みを待つ
            }

            // 新しい行が読み込まれたかチェック
            const afterCount = document.querySelectorAll('.list-group-item-chat, .list-group-item-action').length;
            if (afterCount <= allRows.length) {
                console.log(`🔄 同期: スクロール後も新しい行なし → 終了（計 ${processedCount} 件処理）`);
                break;
            }

            scrollAttempts++;
            console.log(`🔄 同期: スクロールで ${afterCount - allRows.length} 件の新規行を検出（${scrollAttempts}回目）`);
        }
    } catch (err) {
        console.error('🔄 同期エラー:', err);
    }

    hideSyncOverlay();
    syncRunning = false;

    // 新規取得件数を計算
    const countAfter = (await storageGet('LINE_RESERVATIONS', [])).length;
    showSyncCompleteToast(Math.max(0, countAfter - countBefore));

    // 元のチャットに戻る
    if (originalActiveRow) {
        await new Promise(r => setTimeout(r, 400));
        const clickTarget = originalActiveRow.tagName.toLowerCase() === 'a'
            ? originalActiveRow : (originalActiveRow.querySelector('a') || originalActiveRow);
        const nameEl = originalActiveRow.querySelector('.font-weight-bold, h5, .text-truncate, .chat-list-name') || clickTarget;
        ['pointerdown', 'mousedown', 'pointerup', 'mouseup', 'click'].forEach(type => {
            const ev = new MouseEvent(type, { bubbles: true, cancelable: true, view: window, buttons: 1 });
            nameEl.dispatchEvent(ev);
            if (clickTarget !== nameEl) clickTarget.dispatchEvent(ev);
        });
    }

    // 予約モーダルが開いていたら再描画
    const resModal = document.querySelector('.res-modal-overlay');
    if (resModal) {
        const renderFn = resModal.__renderContent;
        if (typeof renderFn === 'function') renderFn();
    }
};

// ==========================================
// 【6.7.1】API直接同期（バックグラウンド同期）
// ==========================================
// api-probe.js (MAIN world) と CustomEvent で通信し、
// DOMクリックなしでLINE APIから直接メッセージを取得・予約解析する。

// --- API同期 状態管理 ---
const _apiSync = {
    botId: null,
    pending: {},           // reqId → { resolve, timer }
    visitedChats: {},      // chatId → timestamp（パッシブ傍受で記録）
    chatListCache: null,   // 最新のチャットリストデータ
    running: false,
    lastActivity: Date.now(),
    idleCursor: null,      // プログレッシブスキャン: 前回サイクルの続きカーソル
    idleScannedTotal: 0,   // プログレッシブスキャン: 累計スキャン件数
    firstCycleComplete: false, // 1巡完了フラグ（完了後はモニタリングモードに移行）
};

// アイドル検知（マウス/キーボード操作を追跡）
document.addEventListener('mousemove', () => { _apiSync.lastActivity = Date.now(); }, { passive: true });
document.addEventListener('keydown', () => { _apiSync.lastActivity = Date.now(); }, { passive: true });

// --- api-probe.js からのイベント受信 ---
document.addEventListener('line-api-sync', (e) => {
    const d = e.detail;
    if (!d) return;

    // botId検出
    if (d.type === 'botId' && d.botId) {
        _apiSync.botId = d.botId;
    }

    // コマンドレスポンス → pending Promise を解決
    if (d.type === 'res' && d.reqId && _apiSync.pending[d.reqId]) {
        const { resolve, timer } = _apiSync.pending[d.reqId];
        clearTimeout(timer);
        delete _apiSync.pending[d.reqId];
        resolve(d);
    }

    // パッシブ: メッセージ傍受 → 訪問済みとして記録
    if (d.type === 'passiveMessages' && d.chatId) {
        _apiSync.visitedChats[d.chatId] = Date.now();
    }

    // パッシブ: チャットリスト傍受 → キャッシュ更新
    if (d.type === 'passiveChatList' && d.data) {
        _apiSync.chatListCache = d.data;
    }
});

// --- 起動時にbotIdを能動的に取得（api-probe.jsの方が先に起動するため、イベントを聞き逃す対策）---
const _tryGetBotId = (attempt = 1) => {
    if (_apiSync.botId || attempt > 5) return;
    apiSyncRequest('getBotId').then(res => {
        if (res.botId) {
            _apiSync.botId = res.botId;
            console.log(`🔄 [API同期] botId取得（試行${attempt}）:`, res.botId);
        } else if (attempt < 5) {
            setTimeout(() => _tryGetBotId(attempt + 1), 3000);
        }
    }).catch(() => {
        if (attempt < 5) setTimeout(() => _tryGetBotId(attempt + 1), 3000);
    });
};
setTimeout(() => _tryGetBotId(), 2000);

// --- api-probe.js へコマンド送信（Promise返却）---
const apiSyncRequest = (action, chatId = null, params = {}) => {
    return new Promise((resolve) => {
        const reqId = `r_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`;
        const timer = setTimeout(() => {
            delete _apiSync.pending[reqId];
            resolve({ error: 'Timeout (15s)' });
        }, 15000);
        _apiSync.pending[reqId] = { resolve, timer };
        document.dispatchEvent(new CustomEvent('line-api-cmd', {
            detail: { action, reqId, chatId, params }
        }));
    });
};

// --- APIメッセージJSON → chatHistory文字列に変換 ---
const parseApiMessagesToHistory = (messagesData) => {
    // メッセージ配列を自動検出
    let messages = null;
    if (Array.isArray(messagesData)) {
        messages = messagesData;
    } else {
        for (const key of ['messages', 'list', 'data']) {
            if (Array.isArray(messagesData?.[key])) { messages = messagesData[key]; break; }
        }
        if (!messages) {
            for (const key of Object.keys(messagesData || {})) {
                if (Array.isArray(messagesData[key]) && messagesData[key].length > 0) {
                    messages = messagesData[key]; break;
                }
            }
        }
    }
    if (!messages || messages.length === 0) return '';

    // タイムスタンプ取得ヘルパー
    const getTs = (msg) => msg.sentTime || msg.createdTime || msg.timestamp || msg.time || 0;

    // タイムスタンプで時系列順にソート
    if (messages.length >= 2) {
        const first = getTs(messages[0]);
        const last = getTs(messages[messages.length - 1]);
        if (first && last && first > last) messages = [...messages].reverse();
    }

    // イベント種別を集計（デバッグ用）
    const typeCounts = {};
    messages.forEach(m => { const t = m.type || 'unknown'; typeCounts[t] = (typeCounts[t] || 0) + 1; });

    // テキストメッセージを抽出して chatHistory 形式に変換
    // LINE API のメッセージ: type="text" → msg.text にテキスト本文
    //                       type="message" → msg.message.text にテキスト本文（ネスト構造の場合）
    let lastDateStr = '';
    const parts = [];

    for (const msg of messages) {
        // テキスト抽出: 直接 or ネスト構造に対応
        let text = '';
        if (msg.type === 'text' && typeof msg.text === 'string') {
            text = msg.text;
        } else if (msg.message && typeof msg.message.text === 'string') {
            text = msg.message.text;
        } else if (typeof msg.text === 'string' && msg.text.length > 1 && msg.type !== 'chatRead') {
            // type不明でもtextフィールドがあれば採用（ただしchatRead等は除外）
            text = msg.text;
        }
        if (!text) continue;

        const ts = getTs(msg);
        if (ts) {
            const d = new Date(typeof ts === 'number' && ts > 1e12 ? ts : ts * 1000);
            if (!isNaN(d.getTime())) {
                lastDateStr = `${d.getFullYear()}/${d.getMonth() + 1}`;
            }
        }
        const datePrefix = lastDateStr || `${new Date().getFullYear()}/${new Date().getMonth() + 1}`;
        parts.push(`[DATE:${datePrefix}]\n${text}`);
    }

    // 初回 + 3件目までは詳細ログ
    if (!parseApiMessagesToHistory._logCount) parseApiMessagesToHistory._logCount = 0;
    if (parseApiMessagesToHistory._logCount < 3) {
        parseApiMessagesToHistory._logCount++;
        const textSample = messages.find(m => m.type === 'text');
        console.log(`🔍 [API同期] メッセージ解析: 全${messages.length}件 types=${JSON.stringify(typeCounts)} テキスト抽出=${parts.length}件`);
        if (textSample) console.log('🔍 [API同期] テキストメッセージ例:', JSON.stringify(textSample).slice(0, 500));
        const hasReservation = parts.some(p => /■[\s　]*\d+[\s　]*月[\s　]*\d+[\s　]*日/.test(p));
        console.log(`🔍 [API同期] ■月日ブロック: ${hasReservation ? 'あり✅' : 'なし'}`);
    }

    let history = parts.join('\n---\n');
    if (history.length > 8000) history = history.slice(-8000);
    return history;
};

// --- API同期メイン処理 ---
// 日付フィルター: full=2日前まで、idle=3日前まで
const API_SYNC_DATE_CUTOFF_FULL_DAYS = 2;
const API_SYNC_DATE_CUTOFF_IDLE_DAYS = 3;

const runApiSync = async (mode = 'full') => {
    if (!_instanceActive || _apiSync.running || syncRunning) return;
    if (!_apiSync.botId) {
        console.log('🔄 [API同期] botId未検出。ページをリロードしてチャットを1つ開いてください。');
        return;
    }

    _apiSync.running = true;
    syncAbortFlag = false;
    const countBefore = (await storageGet('LINE_RESERVATIONS', [])).length;
    let processed = 0, skippedUnread = 0, skippedRecent = 0, skippedOld = 0, scannedPages = 0;
    const processedChatIds = new Set(); // chatId重複排除

    // 日付カットオフ（updatedAtフィルター）
    const cutoffDays = mode === 'full' ? API_SYNC_DATE_CUTOFF_FULL_DAYS : API_SYNC_DATE_CUTOFF_IDLE_DAYS;
    const cutoffTime = Date.now() - cutoffDays * 24 * 60 * 60 * 1000;

    // トースト表示（フルモード時のみ）
    if (mode === 'full') {
        showSyncCompleteToast._suppress = true; // 個別トースト抑制
        showSyncOverlay('🔄 API同期中...');
    }

    try {
        // 1. チャット一覧取得（プログレッシブスキャン）
        // フル: 全ページ取得（最大20ページ）→ 全チャット処理
        // アイドル巡回: 前回カーソルの続きから3ページずつスキャン（1分間隔で繰り返し）
        // モニタリング: 最新1ページのみ → 未訪問チャットを処理
        const isIdle = mode === 'idle';
        const isMonitoring = isIdle && _apiSync.firstCycleComplete;
        const IDLE_PROCESS_LIMIT = 25; // アイドル時の1サイクルあたり処理上限

        // LINE APIのページネーション: raw.next → クエリパラメータ &next= で送信（25件/リクエスト上限）
        const CHAT_LIST_LIMIT = 25;
        const MAX_PAGES = isMonitoring ? 1 : (isIdle ? 3 : 20);
        let reachedOldChats = false;

        // プログレッシブスキャン: 前回の続きカーソルから開始
        let chats = [];
        let cursor = null;
        const isResuming = isIdle && !isMonitoring && _apiSync.idleCursor;
        if (isResuming) {
            cursor = _apiSync.idleCursor;
        }

        if (isMonitoring) {
            console.log('🔄 [API同期] モニタリング同期（最新25件のみ・10分間隔）');
        } else if (isResuming) {
            console.log(`🔄 [API同期] アイドル巡回 続行（累計${_apiSync.idleScannedTotal}件から）`);
        } else if (isIdle) {
            console.log('🔄 [API同期] アイドル巡回スキャン開始（先頭から）');
            _apiSync.idleScannedTotal = 0;
        } else {
            console.log('🔄 [API同期] フル同期開始');
        }

        // 日付ヘルパー（ログ用）
        const fmtDate = (ms) => {
            const d = new Date(ms);
            return `${d.getMonth()+1}/${d.getDate()} ${d.getHours()}:${String(d.getMinutes()).padStart(2,'0')}`;
        };

        for (let page = 0; page < MAX_PAGES; page++) {
            const listRes = await apiSyncRequest('chatList', null, { limit: CHAT_LIST_LIMIT, cursor });
            if (listRes.error || !listRes.data) {
                // カーソル期限切れの可能性 → リセットして次回先頭から
                if (isResuming && page === 0) {
                    console.log('🔄 [API同期] カーソル期限切れ → 次回先頭からリスタート');
                    _apiSync.idleCursor = null;
                    _apiSync.idleScannedTotal = 0;
                } else {
                    console.log('🔄 [API同期] チャット一覧取得失敗:', listRes.error);
                }
                break;
            }
            const raw = listRes.data;
            const pageChats = raw.list || raw.chats || raw.data || [];
            if (!Array.isArray(pageChats) || pageChats.length === 0) {
                // データなし = リストの末尾に到達
                if (isIdle && !isMonitoring) {
                    reachedOldChats = true; // 末尾到達もモニタリング移行トリガー
                }
                break;
            }

            scannedPages++;
            const nextCursor = raw.next || null;

            // ページ情報ログ（日付範囲 + chatIdサンプル）
            const timestamps = pageChats.map(c => c.updatedAt || 0).filter(t => t > 0);
            const visitedCount = pageChats.filter(c => {
                const cid = c.chatId || c.id || c.userId;
                return cid && (_apiSync.visitedChats[cid] || 0) > Date.now() - 30 * 60 * 1000;
            }).length;
            const firstCid = (pageChats[0]?.chatId || '').slice(-8);
            const lastCid = (pageChats[pageChats.length-1]?.chatId || '').slice(-8);
            const dateInfo = timestamps.length > 0
                ? `📅${fmtDate(Math.max(...timestamps))}〜${fmtDate(Math.min(...timestamps))}`
                : '(updatedAtなし)';
            const unvisitedCount = pageChats.length - visitedCount;
            const globalPage = isResuming ? `p${Math.round(_apiSync.idleScannedTotal / CHAT_LIST_LIMIT) + page + 1}` : `p${page + 1}`;
            console.log(`🔄 [API同期] ${globalPage}: ${pageChats.length}件 ${dateInfo} 🆔${firstCid}..${lastCid} 未訪問${unvisitedCount}件${nextCursor ? '' : ' [最終]'}`);

            // ページ内の古いチャット数チェック
            const oldCount = pageChats.filter(c => {
                const ut = c.updatedAt || 0;
                return ut > 0 && ut < cutoffTime;
            }).length;

            chats = chats.concat(pageChats);

            // 終了判定: 80%以上が古い → これ以上先は不要
            if (oldCount >= pageChats.length * 0.8) {
                console.log(`🔄 [API同期] ${globalPage}: ${oldCount}/${pageChats.length}件が${cutoffDays}日以上前 → スキャン終了`);
                reachedOldChats = true;
                break;
            }

            cursor = nextCursor;
            if (!cursor || pageChats.length < CHAT_LIST_LIMIT) break;

            await new Promise(r => setTimeout(r, isIdle ? 200 : 500));

            // アイドル: ユーザー操作再開で中断
            if (isIdle && Date.now() - _apiSync.lastActivity < 5000) {
                console.log('🔄 [API同期] ユーザー操作検知 → スキャン中断');
                break;
            }
        }

        // プログレッシブスキャン: 次回用カーソル保存
        if (isIdle && !isMonitoring) {
            _apiSync.idleScannedTotal += chats.length;
            if (cursor && !reachedOldChats) {
                // まだ先がある → 次回サイクルで続行
                _apiSync.idleCursor = cursor;
            } else {
                // 末尾到達 or 古いチャットに到達 → カーソルリセット
                _apiSync.idleCursor = null;
            }
        }

        const progressInfo = isIdle && !isMonitoring ? ` (累計${_apiSync.idleScannedTotal}件${_apiSync.idleCursor ? '・続きあり' : '・完了'})` : '';
        console.log(`🔄 [API同期] ${scannedPages}ページ・${chats.length}件スキャン完了${progressInfo}。フィルタリング中...（${cutoffDays}日以内のみ）`);
        if (mode === 'full') updateSyncOverlayMsg(`🔄 ${chats.length}件のチャットを確認中...`);

        // 2. 各チャットを処理
        for (let i = 0; i < chats.length; i++) {
            if (syncAbortFlag || !_instanceActive) break;

            // アイドル: 処理上限チェック
            if (isIdle && processed >= IDLE_PROCESS_LIMIT) {
                console.log(`🔄 [API同期] アイドル: ${IDLE_PROCESS_LIMIT}件処理済み → 次のサイクルへ`);
                break;
            }

            const chat = chats[i];
            const chatId = chat.chatId || chat.id || chat.userId;
            if (!chatId) continue;

            // chatId重複排除（同一syncラン内）
            if (processedChatIds.has(chatId)) continue;
            processedChatIds.add(chatId);

            // updatedAt日付フィルター: カットオフ以前のチャットはスキップ
            const updatedAt = chat.updatedAt || 0;
            if (updatedAt > 0 && updatedAt < cutoffTime) {
                skippedOld++;
                continue;
            }

            // 未読 → スキップ（既読つけない）
            if (chat.read === false) { skippedUnread++; continue; }

            // 最近訪問済み → スキップ（アイドルモード時のみ、30分以内）
            // フルモード（手動同期）では全チャットを処理する
            if (isIdle) {
                const lastVisit = _apiSync.visitedChats[chatId] || 0;
                if (Date.now() - lastVisit < 30 * 60 * 1000) { skippedRecent++; continue; }
            }

            // アイドルモード: ユーザー操作再開で中断
            if (isIdle && Date.now() - _apiSync.lastActivity < 5000) {
                console.log('🔄 [API同期] ユーザー操作検知 → 処理中断');
                break;
            }

            // 顧客名取得（nickname=店舗設定の表示名を優先、なければLINE登録名）
            const profileNickname = chat.profile?.nickname || '';
            const profileName = chat.profile?.name || chat.name || '';
            if (!profileName && !profileNickname) continue;
            const baseName = profileNickname ? profileNickname.split('(')[0].trim() : profileName;
            const customerName = baseName.replace(/(さん|様)$/, '').trim();
            const ageMatch = profileNickname.match(/\((\d+)\)/);
            const customerId = ageMatch ? `${customerName}(${ageMatch[1]})` : customerName;

            // メッセージ取得
            if (mode === 'full') updateSyncOverlayMsg(`🔄 API同期中... (${processed + 1}/${chats.length - skippedUnread - skippedOld}) ${customerName}`);

            const msgRes = await apiSyncRequest('messages', chatId);
            if (msgRes.error || !msgRes.data) {
                console.log(`🔄 [API同期] メッセージ取得失敗 ${customerName}:`, msgRes.error);
                await new Promise(r => setTimeout(r, 2000));
                continue;
            }

            // 訪問済み記録
            _apiSync.visitedChats[chatId] = Date.now();

            // メッセージ → chatHistory形式 → 予約保存
            const chatHistory = parseApiMessagesToHistory(msgRes.data);
            if (chatHistory) {
                const chatHref = `https://chat.line.biz/${_apiSync.botId}/chat/${chatId}`;
                await saveReservationFromHistory(customerName, customerId, chatHistory, true, 'apiSync', chatHref);
            }

            processed++;

            // レート制限（2秒間隔）
            await new Promise(r => setTimeout(r, 2000));
        }

        // アイドル巡回: 古いチャット到達 or リスト末尾 → モニタリングモードへ
        if (isIdle && !isMonitoring) {
            if (reachedOldChats || !_apiSync.idleCursor) {
                _apiSync.firstCycleComplete = true;
                const reason = reachedOldChats ? `${cutoffDays}日前到達` : 'リスト末尾到達';
                console.log(`🔄 [API同期] アイドル巡回完了（${reason}・累計${_apiSync.idleScannedTotal}件） → モニタリングモードに移行`);
            }
        }
    } catch (err) {
        console.error('🔄 [API同期] エラー:', err);
    } finally {
        _apiSync.running = false;
        if (mode === 'full') hideSyncOverlay();
    }

    const countAfter = (await storageGet('LINE_RESERVATIONS', [])).length;
    const newCount = Math.max(0, countAfter - countBefore);
    console.log(`🔄 [API同期] 完了: ${processed}件処理 / 新規${newCount}件 / 未読スキップ${skippedUnread} / 古い${skippedOld}件スキップ / 訪問済スキップ${skippedRecent} (${scannedPages || '?'}ページスキャン)`);

    // クールダウンタイマー更新（フル/アイドル共通）
    _apiSyncLastRunTime = Date.now();

    if (newCount > 0 || mode === 'full') showSyncCompleteToast(newCount);
    return { processed, newCount, skippedUnread, skippedRecent, skippedOld };
};

// --- アイドル時自動同期スケジューラ ---
const API_SYNC_IDLE_MS = 60000;              // 60秒無操作で発動判定
const API_SYNC_COOLDOWN_CRAWL_MS = 60000;    // 巡回中: 1分クールダウン
const API_SYNC_COOLDOWN_MONITOR_MS = 600000; // モニタリング: 10分クールダウン
let _apiSyncIdleTimer = null;
let _apiSyncLastRunTime = 0;                 // 最後に同期が完了した時刻

const scheduleApiIdleSync = () => {
    if (_apiSyncIdleTimer) clearTimeout(_apiSyncIdleTimer);
    _apiSyncIdleTimer = setTimeout(async () => {
        if (!_instanceActive) return;
        if (!_apiSync.running && !syncRunning && _apiSync.botId) {
            const cooldown = _apiSync.firstCycleComplete ? API_SYNC_COOLDOWN_MONITOR_MS : API_SYNC_COOLDOWN_CRAWL_MS;
            const sinceLastRun = Date.now() - _apiSyncLastRunTime;
            const sinceLastActivity = Date.now() - _apiSync.lastActivity;
            if (sinceLastActivity >= API_SYNC_IDLE_MS && sinceLastRun >= cooldown) {
                if (_apiSync.firstCycleComplete) {
                    console.log('🔄 [API同期] アイドル検知 → モニタリング同期（最新25件・10分間隔）');
                } else {
                    console.log('🔄 [API同期] アイドル検知 → 巡回スキャン（1分間隔）');
                }
                await runApiSync('idle');
                _apiSyncLastRunTime = Date.now();
            }
        }
        scheduleApiIdleSync(); // 次回チェック（60秒後）
    }, API_SYNC_IDLE_MS);
};

// --- 初期化: ページ安定後にスケジュール開始 ---
setTimeout(() => {
    if (_instanceActive) {
        scheduleApiIdleSync();
        console.log('🔄 [API同期] アイドル同期スケジューラ起動（巡回1分→モニタリング10分）');
    }
}, 5000);

// ==========================================
// 【6.8】ポータルサイト シフト同期機能
// ==========================================

// ポータルサイト JSON API エンドポイント（後から LINE_CONFIG.portalJsonUrl で上書き可能）
const PORTAL_JSON_URL = 'https://ranking-deli.jp/ajax/user/s_schedule.json';
// JSON APIのデフォルトPOSTパラメータ（date_num は除く。LINE_CONFIG.portalPostParams で設定する）
const PORTAL_DEFAULT_POST_PARAMS = '';

// 駅チカURLから店舗パラメータを抽出
const parsePortalShopUrl = (url) => {
    try {
        const u = new URL(url);
        if (!u.hostname.includes('ranking-deli.jp')) return { ok: false, error: 'ranking-deli.jp のURLを入力してください' };
        // パスから shopurl と autonum を抽出
        // 例: /fuzoku/style4/9/shop/17418/ → shopurl=fuzoku/style4/9/shop/17418/, autonum=17418
        const path = u.pathname.replace(/^\//, '').replace(/\/$/, '') + '/';
        const autonumMatch = path.match(/\/(\d+)\/$/);
        if (!autonumMatch) return { ok: false, error: 'URLから店舗IDを特定できませんでした' };
        return { ok: true, autonum: autonumMatch[1], shopurl: path };
    } catch { return { ok: false, error: 'URLの形式が正しくありません' }; }
};

// ポータルの店舗ページHTMLから追加パラメータを抽出
const extractPortalParamsFromPage = (html) => {
    const params = { s3shopurl: '', tel: '', contract_plan: '3' };
    // s3shopurl: fuzoku-images.ranking-deli.jp/XXXXX/ パターン
    const s3Match = html.match(/https?:\/\/fuzoku-images\.ranking-deli\.jp\/(\d+)\//);
    if (s3Match) params.s3shopurl = `https://fuzoku-images.ranking-deli.jp/${s3Match[1]}/`;
    // tel: 電話番号パターン（ヘッダーや店舗情報から）
    const telMatch = html.match(/tel[=:"']\s*([\d-]{10,13})/i) || html.match(/(0\d{1,4}-\d{1,4}-\d{3,4})/);
    if (telMatch) params.tel = telMatch[1];
    // contract_plan: スクリプトやhiddenフィールドから
    const cpMatch = html.match(/contract_plan[=:"']\s*(\d+)/);
    if (cpMatch) params.contract_plan = cpMatch[1];
    return params;
};

// POST パラメータ文字列を構築
const buildPortalPostParams = (autonum, shopurl, extra = {}) => {
    const parts = [
        `autonum=${encodeURIComponent(autonum)}`,
        `shopurl=${encodeURIComponent(shopurl)}`,
        `s3shopurl=${encodeURIComponent(extra.s3shopurl || '')}`,
        'page=1', 'media=',
        `tel=${encodeURIComponent(extra.tel || '')}`,
        'play_now_flg=1', 'ofc=',
        `contract_plan=${extra.contract_plan || '3'}`,
        'e_plan_flg=0', 'type_id=', 'order_id=',
    ];
    return parts.join('&');
};

// URL入力 → ページ取得 → パラメータ抽出 → テスト → 保存 の全フロー
const validateAndSavePortalConfig = async (url) => {
    // 1. URL解析
    const parsed = parsePortalShopUrl(url);
    if (!parsed.ok) return parsed;

    // 2. ページHTML取得（background.js経由）
    let extraParams = {};
    try {
        const pageResult = await new Promise(resolve => chrome.runtime.sendMessage(
            { type: 'FETCH_PORTAL_PAGE', url },
            resolve
        ));
        if (pageResult?.ok) {
            extraParams = extractPortalParamsFromPage(pageResult.html);
            console.log('📡 ページから抽出したパラメータ:', extraParams);
        } else {
            console.warn('📡 ページ取得失敗（URL解析結果で続行）:', pageResult?.error);
        }
    } catch (err) {
        console.warn('📡 ページ取得エラー（URL解析結果で続行）:', err);
    }

    // 3. POSTパラメータ構築
    const postParams = buildPortalPostParams(parsed.autonum, parsed.shopurl, extraParams);

    // 4. テストAPI呼び出し（date_num=0 で今日のシフトを取得してみる）
    try {
        const testResult = await new Promise(resolve => chrome.runtime.sendMessage(
            { type: 'FETCH_PORTAL_JSON', url: PORTAL_JSON_URL, body: `date_num=0&${postParams}` },
            resolve
        ));
        if (!testResult?.ok) return { ok: false, error: `API接続失敗: ${testResult?.error || '不明'}` };
        if (!testResult.data?.schedule_list) return { ok: false, error: 'スケジュールデータが取得できませんでした' };

        // テスト成功 → schedule_list からキャスト数を確認
        const doc = new DOMParser().parseFromString(testResult.data.schedule_list, 'text/html');
        const castCount = doc.querySelectorAll('li.schedule-box').length;

        // 5. LINE_CONFIG に保存
        const config = await storageGet('LINE_CONFIG', {});
        config.portalJsonUrl = PORTAL_JSON_URL;
        config.portalPostParams = postParams;
        config.portalShopUrl = url;
        config.portalShopName = `店舗 ${parsed.autonum}`;
        await storageSet('LINE_CONFIG', config);

        return { ok: true, autonum: parsed.autonum, castCount, extraParams };
    } catch (err) {
        return { ok: false, error: `テスト中にエラー: ${err.message}` };
    }
};

// 名前正規化（スペース・記号・全角数字を除去して比較用文字列を生成）
const normalizeForMatch = (str) => {
    if (!str) return '';
    return str
        .replace(/[\s\u3000　]/g, '')          // スペース・全角スペース除去
        .replace(/No\.?/gi, '')                 // "No." 除去
        .replace(/[０-９]/g, c => String.fromCharCode(c.charCodeAt(0) - 0xFEE0)) // 全角数字→半角
        .replace(/[ａ-ｚＡ-Ｚ]/g, c => String.fromCharCode(c.charCodeAt(0) - 0xFEE0)) // 全角英字→半角
        .toLowerCase();
};

// ポータルサイトのHTMLを解析してシフト情報を抽出
// ※ CSSセレクタはここに集約。サイト変更時はこの関数のみ修正する。
// timeSelector: 今日は '.waiting-cont.today marquee'、明日は '.waiting-cont marquee'（クラス不問）
const parsePortalSchedule = (html, timeSelector = '.waiting-cont.today marquee') => {
    const parser = new DOMParser();
    const doc = parser.parseFromString(html, 'text/html');
    const results = [];

    doc.querySelectorAll('li.schedule-box').forEach(box => {
        // キャスト名（.age span を除いたテキスト）
        const nameEl = box.querySelector('.data-name.ellipsis');
        if (!nameEl) return;
        const ageSpan = nameEl.querySelector('.age');
        if (ageSpan) ageSpan.remove();
        const rawName = nameEl.textContent.trim(); // 例: "No.006　園田"

        // シフト時間（セレクターは呼び出し元が指定）
        const timeEl = box.querySelector(timeSelector);
        if (!timeEl) return;
        const times = [...timeEl.textContent.matchAll(/(\d{1,2}:\d{2})/g)].map(m => m[1]);
        if (times.length < 2) return;

        // No.番号を抽出
        const noMatch = rawName.match(/(\d+)/);
        const no = noMatch ? parseInt(noMatch[1], 10) : null;

        results.push({
            rawName,           // "No.006　園田"
            no,                // 6
            shiftStart: times[0], // "18:00"
            shiftEnd:   times[1], // "22:00"
        });
    });

    return results;
};

// ポータルの営業日境界: 午前5時でリセット（0:00〜4:59はポータル上では前日扱い）
const PORTAL_DAY_BOUNDARY_HOUR = 5;
const getPortalToday = () => {
    const now = new Date();
    if (now.getHours() < PORTAL_DAY_BOUNDARY_HOUR) {
        now.setDate(now.getDate() - 1);
    }
    return now;
};

// ポータルから取得した情報を LINE_CASTS の shiftStart/shiftEnd（および tomorrowShiftStart/End）に反映
const syncPortalShifts = async () => {
    const config = await storageGet('LINE_CONFIG', {});
    const jsonUrl = config.portalJsonUrl || PORTAL_JSON_URL;
    const baseParams = config.portalPostParams || PORTAL_DEFAULT_POST_PARAMS;

    if (!baseParams) {
        console.warn('📡 ポータル連携が未設定です。設定パネルの「🏪 ポータル連携」から店舗URLを登録してください。');
        return { ok: false, updatedCount: 0 };
    }

    // 今日・明日を並列で取得（background.js 経由でCORS回避）
    const [todayResult, tomorrowResult] = await Promise.all([
        new Promise(resolve => chrome.runtime.sendMessage(
            { type: 'FETCH_PORTAL_JSON', url: jsonUrl, body: `date_num=0&${baseParams}` },
            resolve
        )),
        new Promise(resolve => chrome.runtime.sendMessage(
            { type: 'FETCH_PORTAL_JSON', url: jsonUrl, body: `date_num=1&${baseParams}` },
            resolve
        )),
    ]);

    if (!todayResult?.ok && !tomorrowResult?.ok) {
        console.error('🔴 ポータル取得失敗:', todayResult?.error);
        return { ok: false, updatedCount: 0 };
    }

    const allCasts = await storageGet('LINE_CASTS', []);
    // ポータル営業日境界対応: 午前5時前はdate_num=0が前日のデータを返すため、前日を「今日」として扱う
    const today = getPortalToday();
    const tomorrow = new Date(today);
    tomorrow.setDate(tomorrow.getDate() + 1);
    console.log(`📡 ポータル営業日: 今日=${today.toLocaleDateString('ja-JP')} 明日=${tomorrow.toLocaleDateString('ja-JP')}${new Date().getHours() < PORTAL_DAY_BOUNDARY_HOUR ? ' (5時前のため前日扱い)' : ''}`);
    let updatedCount = 0;

    // キャストを照合（No.→名前の順）。なければ自動追加する
    const findOrCreateCast = (pc) => {
        let matched = allCasts.find(c => {
            if (pc.no !== null && parseInt(c.no, 10) === pc.no) return true;
            const cNorm = normalizeForMatch((c.lastName || '') + (c.firstName || ''));
            const pcNorm = normalizeForMatch(pc.rawName);
            return cNorm === pcNorm || normalizeForMatch(c.lastName || '') === pcNorm;
        });
        if (!matched) {
            // 名簿に存在しない → No. と苗字だけで自動追加
            const lastName = pc.rawName.replace(/^No\.\d+[\s\u3000　]+/, '').trim();
            matched = {
                no: String(pc.no ?? ''),
                lastName,
                firstName: '',
                shiftStart: 0,
                shiftEnd: 0,
                isFullyBooked: false,
                isFullyBookedDate: '',
            };
            allCasts.push(matched);
            console.log(`➕ キャスト自動追加: No.${matched.no} ${matched.lastName}`);
        }
        return matched;
    };

    // 今日のシフト更新（date_num=0 は今日のページなのでクラス不問で全件取得）
    if (!todayResult?.ok) {
        console.warn('📡 [今日] 取得失敗:', todayResult?.error);
    } else {
        const todayTotalBoxes = new DOMParser().parseFromString(todayResult.data.schedule_list, 'text/html').querySelectorAll('li.schedule-box').length;
        const todayCasts = parsePortalSchedule(todayResult.data.schedule_list, '.waiting-cont marquee');
        console.log(`📡 [今日] schedule-box 総数:${todayTotalBoxes} → 取得:${todayCasts.length}件`, todayCasts.map(c => `${c.rawName} ${c.shiftStart}〜${c.shiftEnd}`));
        for (const pc of todayCasts) {
            const matched = findOrCreateCast(pc);
            const [sh, sm] = pc.shiftStart.split(':').map(Number);
            const [eh, em] = pc.shiftEnd.split(':').map(Number);
            matched.shiftStart = new Date(today.getFullYear(), today.getMonth(), today.getDate(), sh, sm, 0, 0).getTime();
            const endDate = new Date(today.getFullYear(), today.getMonth(), today.getDate(), eh, em, 0, 0);
            // 深夜またぎ対応: 終了時刻が開始時刻より早い場合は翌日扱い（例: 18:00〜02:00）
            if (eh < sh || (eh === sh && em < sm)) endDate.setDate(endDate.getDate() + 1);
            matched.shiftEnd = endDate.getTime();
            updatedCount++;
        }
    }

    // 明日のシフト更新
    let tomorrowCount = 0;
    let tomorrowError = null;
    let tomorrowCastsResult = [];
    let tomorrowTotalBoxes = 0;
    if (!tomorrowResult?.ok) {
        tomorrowError = tomorrowResult?.error || '取得失敗';
        console.warn('📡 [明日] 取得失敗:', tomorrowError);
    } else {
        // 明日はクラス不問（.today / .normal-other-than-today 両方が明日出勤の可能性あり）
        tomorrowCastsResult = parsePortalSchedule(tomorrowResult.data.schedule_list, '.waiting-cont marquee');
        tomorrowCount = tomorrowCastsResult.length;
        tomorrowTotalBoxes = new DOMParser().parseFromString(tomorrowResult.data.schedule_list, 'text/html').querySelectorAll('li.schedule-box').length;
        console.log(`📡 [明日] schedule-box 総数:${tomorrowTotalBoxes} → 取得:${tomorrowCount}件`, tomorrowCastsResult.map(c => `${c.rawName} ${c.shiftStart}〜${c.shiftEnd}`));
        for (const pc of tomorrowCastsResult) {
            const matched = findOrCreateCast(pc);
            const [sh, sm] = pc.shiftStart.split(':').map(Number);
            const [eh, em] = pc.shiftEnd.split(':').map(Number);
            matched.tomorrowShiftStart = new Date(tomorrow.getFullYear(), tomorrow.getMonth(), tomorrow.getDate(), sh, sm, 0, 0).getTime();
            const tmEndDate = new Date(tomorrow.getFullYear(), tomorrow.getMonth(), tomorrow.getDate(), eh, em, 0, 0);
            // 深夜またぎ対応
            if (eh < sh || (eh === sh && em < sm)) tmEndDate.setDate(tmEndDate.getDate() + 1);
            matched.tomorrowShiftEnd = tmEndDate.getTime();
        }
    }

    if (updatedCount > 0 || tomorrowCount > 0) {
        await storageSet('LINE_CASTS', allCasts);
        const _pt = getPortalToday();
        await storageSet('LINE_SHIFT_SYNC_DATE', `${_pt.getFullYear()}-${String(_pt.getMonth()+1).padStart(2,'0')}-${String(_pt.getDate()).padStart(2,'0')}`);
    }

    return { ok: true, updatedCount, tomorrowCount, tomorrowError };
};

// シフト同期トーストを表示
const showShiftSyncToast = (updatedCount, tomorrowCount = 0, tomorrowError = null) => {
    const existing = document.querySelector('.shift-sync-toast');
    if (existing) existing.remove();
    const toast = document.createElement('div');
    toast.className = 'shift-sync-toast';
    toast.style.cssText = 'position:fixed;top:20px;right:20px;z-index:9999999;background:#7c3aed;color:#fff;padding:10px 16px;border-radius:10px;font-size:13px;font-weight:500;box-shadow:0 4px 16px rgba(0,0,0,0.25);opacity:1;transition:opacity 0.6s ease;pointer-events:none;max-width:320px;line-height:1.6;';
    const todayLine  = `📌 今日: ${updatedCount}件`;
    const tomorrowLine = tomorrowError
        ? `🚀 明日: ❌ ${tomorrowError}`
        : `🚀 明日: ${tomorrowCount}件`;
    toast.innerHTML = `📡 シフト同期完了<br><span style="font-size:11px;opacity:0.9;">${todayLine}<br>${tomorrowLine}</span>`;
    document.body.appendChild(toast);
    setTimeout(() => { toast.style.opacity = '0'; }, 4500);
    setTimeout(() => { toast.remove(); }, 5300);
};

// ==========================================
// 【7】初期化処理とイベント監視開始
// ==========================================
// 48時間以上前に終了した予約を自動削除
const cleanupOldReservations = async () => {
    const threshold = Date.now() - 48 * 3600 * 1000;
    const saved = await storageGet('LINE_RESERVATIONS', []);
    const filtered = saved.filter(r => r.endTime >= threshold);
    if (filtered.length < saved.length) {
        await storageSet('LINE_RESERVATIONS', filtered);
        console.log(`🧹 古い予約を ${saved.length - filtered.length} 件削除しました`);
    }
};

migrateStorage().then(() => {

    normalizeCastData();
    cleanupOldReservations();
    resetExpiredFullyBooked(); // isFullyBooked を翌日に自動リセット
    debouncedCheckChatHistory();

    // APIキー未設定チェック（起動時にバナー表示）
    storageGet('GEMINI_API_KEY').then(key => {
        if (!key) {
            setTimeout(() => showApiKeyMissingBanner(), 1500);
        }
    });

    // ポータルシフトの日次自動同期（当日未取得なら自動実行）
    // ポータル営業日境界（午前5時）に合わせた判定: 5時前は前日扱い
    storageGet('LINE_SHIFT_SYNC_DATE', '').then(lastDate => {
        const _ptAuto = getPortalToday();
        const portalToday = `${_ptAuto.getFullYear()}-${String(_ptAuto.getMonth()+1).padStart(2,'0')}-${String(_ptAuto.getDate()).padStart(2,'0')}`;
        if (lastDate !== portalToday) {
            setTimeout(() => {
                syncPortalShifts().then(({ ok, updatedCount, tomorrowCount, tomorrowError }) => {
                    if (ok) showShiftSyncToast(updatedCount, tomorrowCount, tomorrowError);
                }).catch(err => console.warn('🏪 シフト自動同期エラー:', err));
            }, 2000); // ページ読み込み完了を少し待ってから実行
        }
    });

    observer.observe(document.body, { childList: true, subtree: true });

    // LINE純正「受信メッセージのプレビュー」ドロップダウンを抑制
    // ただし拡張機能がプレビュー自動化中（is-automating-preview）はスキップ
    new MutationObserver((mutations) => {
        if (!_instanceActive) return;
        if (document.body.classList.contains('is-automating-preview')) return;
        for (const mut of mutations) {
            // DOM追加パターン（Reactがポップアップを動的に追加する場合）
            if (mut.type === 'childList') {
                for (const node of mut.addedNodes) {
                    if (node.nodeType !== 1) continue;
                    if (node.textContent.includes('受信メッセージのプレビュー')) {
                        node.style.setProperty('display', 'none', 'important');
                        break;
                    }
                }
            }
            // クラス変更パターン（Bootstrap が show クラスを追加する場合）
            if (mut.type === 'attributes') {
                const el = mut.target;
                if (el.nodeType !== 1) continue;
                if (el.classList.contains('dropdown-menu') && el.classList.contains('show') &&
                    el.textContent.includes('受信メッセージのプレビュー')) {
                    el.style.setProperty('display', 'none', 'important');
                    break;
                }
            }
        }
    }).observe(document.body, { childList: true, subtree: true, attributes: true, attributeFilter: ['class'] });

    document.addEventListener('mouseover', (e) => {
        lastMouseX = e.clientX;
        lastMouseY = e.clientY;
        let row = e.target.closest('.list-group-item-chat');
        if (row && row.textContent.includes('対応済み')) row = null;

        const modal = document.querySelector('.my-preview-modal');
        const overModal = modal && modal.contains(e.target);

        if (row || overModal) clearTimeout(closeTimeout);

        if (row) {
            if (row !== activeChatRow && row !== pendingChatRow) {
                clearTimeout(hoverTimer);
                pendingChatRow = row;
                hoverTimer = setTimeout(() => {
                    pendingChatRow = null;
                    if (!syncRunning) handlePreviewAutomation(row);
                }, 300);
            }
        } else if (!overModal) {
            clearTimeout(hoverTimer);
            pendingChatRow = null;

            if (activeChatRow !== null || document.querySelector('.my-preview-modal')) {
                activeChatRow = null;
                currentProcessId++;
                document.body.classList.remove('is-automating-preview');
                if (modal) closeTimeout = setTimeout(closePreview, 300);
            }
        }
    }, false);

    document.addEventListener('mousedown', (e) => {
        const selectBtn = e.target.closest('button.btn-primary');
        const modal = e.target.closest('.modal, div[role="dialog"]');

        if (selectBtn && selectBtn.textContent.trim() === '選択' && modal) {
            let checkCount = 0;
            const checkInterval = setInterval(() => {
                checkCount++;
                const textarea = getLineTextarea();

                if (textarea && /\[([^\]]*)\]/.test(textarea.value)) {
                    clearInterval(checkInterval);
                    insertIntoTextarea(textarea.value);
                } else if (checkCount >= 10) {
                    clearInterval(checkInterval);
                }
            }, 100);
        }
    }, true);

    // =====================================================
    // 🔥 Hot Reload polling（開発用・dev-server.js 起動時のみ有効）
    // dev-server.js 未起動時はバックオフで間隔を伸ばし、コンソールエラーを抑制
    // =====================================================
    {
        let _hrVersion = null;
        let _hrFailCount = 0;
        const HR_BASE_INTERVAL = 3000;
        const HR_MAX_INTERVAL = 60000;
        const scheduleHRPoll = () => {
            const delay = Math.min(HR_BASE_INTERVAL * Math.pow(2, _hrFailCount), HR_MAX_INTERVAL);
            setTimeout(async () => {
                if (!_instanceActive) return;
                if (document.hidden) { scheduleHRPoll(); return; }
                try {
                    const r = await fetch('http://localhost:9876', { cache: 'no-store' });
                    const v = await r.text();
                    _hrFailCount = 0;
                    if (_hrVersion !== null && v !== _hrVersion) {
                        chrome.runtime.sendMessage({ type: '_HOT_RELOAD' });
                    }
                    _hrVersion = v;
                } catch {
                    _hrFailCount = Math.min(_hrFailCount + 1, 10);
                }
                scheduleHRPoll();
            }, delay);
        };
        scheduleHRPoll();
    }

});
 
