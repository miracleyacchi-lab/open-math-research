# SHARED_SPINE / DirectFour 後の薄い A5 接続

基準 GitHub: a3715976397b019def670ff2ec782719052c0f31。Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6)、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。厳格: -j1 -M3350 -DwarningAsError=true。標準独立: leanchecker -v。共用ロック・MemAvailable 4,450,000 KiB の下限を維持。

| 工程 | 判定 | 厳格 / 公理 / 独立（秒） | 工程全体の最大子RSS KiB |
|---|---|---:|---:|
| Thin A 実 root | interpreter memory exception、独立なし | 計上なし | 3,434,056 |
| Thin B 局所の無条件 GridSpan | PASS | 3.335 / 2.222 / 5.687 | 3,148,000 |
| Thin B の実 DirectFour+高欠損+A5 | PASS | 2.840 / 2.885 / 4.333 | 3,446,816 |

最大子RSSは厳格工程単独の瞬間値ではない。原失敗は Diagnostic、合格した厳格・公理・kernel・receipt・入力は Verified。ThinBInitial は修正前の型指定失敗で、合格と別。

対象: official_after_direct_four_a5_thinB_1015 は凍結済みの DirectFour+全高欠損 cut を消費し、a=5 ∧ c=a+b+1 ∧ 40≤b ∧ expected a b c=(a*(2*b+3))⌈/⌉4 を次に除外する。元のrank-Four等式は不変。b≥40 は m≥20 を使う容量算術への部分化。独立の全高欠損経路では A5 幅40以上が新しい接続。最新 A17第三群・奇数D2 を保持した根においては旧 AllFour で A5 は既に除外済みであり、本件は最新根の追加除外ではない。

静的差分: 旧 A5-large の Direct+high 増分は9件/2,296,424 B。A は旧容量と assembly を読み込まず、既存short-shiftと既存canonical-widthを用いたが不合格。B は ThirdActualWidthCompletion103 を直接消費し、a=5 の実ラベル・行由来を供給した。省いた旧 capacity+assembly+canonical の .olean は 1,042,504 B、新局所 object 429,576 B、単純差 612,928 B（cut objectを除く）。これは実RSS測定とは別。最新根は旧 AllFour 経由で3つの旧オブジェクトを既に読み込むので、Bを追加するだけでは最新根の合成の依存を削れない。

残り: 独立高経路は a=5 幅40未満、a=4 全軸、および後続の旧切断を保持する接続が未完。最新 A17第三群+D2 に全高欠損を実際に消費する工程は別に残る。高欠損の既存整数部分を全域とはしない。これらのスコープ・依存の未統合を数学的な未証明と混同しない。

再現: 既存の固定版 workspace/Mathlib cache、legacy overlayと直前の凍結済み根が必要。これは最小増分で、旧トランジティブ全体の複製ではない。ACTIVE-INPUT-PINS.tsv を参照。Verified の生ログ・receipt・入力は原封印を維持。Replay の原レシピは source と同一の作業ディレクトリを想定しており、元位置は h3-thin-a5-1015.qqH6MT。

PendingB29 は別件・未検証。枝29≤b<40の候補を記載し、b≥40と行由来は合格済みBを参照する。作業中にLean/leanchecker・共用ロック・検証予約を起動していない。後で明示的に検証する場合のコマンドは bash PendingB29/replay-pending-a5-b29.sh WORKSPACE Verified/Local（実パスを渡す）。
