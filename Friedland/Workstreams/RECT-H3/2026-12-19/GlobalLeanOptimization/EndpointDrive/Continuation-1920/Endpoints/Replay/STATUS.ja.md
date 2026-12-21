# 19:20 continuation: HIGHER wide sqrt + SHARED_SPINE high-deficit

消費側: `OfficialAfterHigherAndCase3aHigh1920.lean`.
`RectangularH3.Backwards107.official_after_higher_and_case3a_high_1920 :
H3Exact ↔ Ends (afterHit scopeAfterHigherWideSqrt1828 sharedSpineCase3aHighHit0848)`。

既存の `official_after_higher_wide_sqrt_1828` と
`valid_case3a_high_split_minimum_0925` を直接消費する無仮定の公式残存域同値。
元ScopeはD7/D9/A17第五群等を保ち、更に19:20以前のHIGHER広幅平方根枝
とCase 3a高欠損を順に切る。今回の正確な新規除外は、既存 HIGHER後Scopeと
Capの交差のうち
`13 ≤ a ∧ L a b + 10 ≤ deficit a b c ∧ 2 * deficit a b c ≤ 3 * b`。
小欠損層、他のHIGHER枝、全H3を閉じる主張ではない。

## 同名宣言衝突とK起動対策

R1 は旧並行ルートの relink Valid を試し、canonical
`SharedSpineSchubertIncidence` と `SharedSpineSchubertIncidenceLight1159`
が同じ `RectangularH3.SharedSpine.nestedFrameChart` を導入するため、
import時点で失敗した。OOMではない。既存の幾何証明は変更しない。
R2 は凍結済み canonical `Case3aValidMinimum0925` に取り替え、
原receiptの直接2依存とハッシュを一致させて通常Strictで合成。
HIGHER側の選択オブジェクトは変更0件。`Coverage` と
`ThirdFiniteOverlapRecovered` は18:54に独立検証した薄型オブジェクト、
SIX_ONEの各2個も既存の正しいピンを選択した。静的和集合5061ヘッダ、未知0。
上限変更なし。R2 KはLeanCheckerの探索パス列挙中にタイムアウト、
R3のsymlink投影では探索器がルートoleanを列挙できなかった。どちらも
証明項をリプレイしてからの失敗ではない。R4では同じStrict対象と輸入先を
通常ファイルへ投影。判定器は同じ `leanchecker -v`、17秒制限。

## 移植

1. `SELECTED-LEAN-PATH` を環境パスに移変換し、19:20以前の公式HIGHER根と
   同じ検索順、凍結canonical Valid、薄型2オブジェクトを復元する。
   `CANONICAL-VALID-PINS.tsv`、`OBJECT-SELECTION-SUMMARY.log` を確認。
2. 単独Strictは Lean 4.33.1 `lean -j1 -M3350 -DwarningAsError=true -R <targetdir> -o <target>.olean <target>.lean`。
   実績は `replay.sh` / R2 Strict生ログ。
3. 原パスを復元後、`materialize-kernel-path.py <replay-dir> <new-regular-path>`
   を使い、3587の非sysrootの .olean および4854の .private/.serverを
   同一SHAで検査して通常ファイルだけを厳選する。パス表の箇所は移変換する。
   stock toolchainのsysrootは変えない。検索列挙機構は変更しない。
4. 共有flock、MemAvailable ≥ 4,450,000KiBを維持。ソース、出力olean、R2 Strictの
   SHAをK前に検査する。実績は `replay-k-only.sh` / R4 Kernel生ログ。

## 受理結果

R2通常Strict exit0: 3.946秒、ピーク3,080,992 KiB。
R4独立Kernel exit0: 1.890秒、ピーク2,648,960 KiB。
全公理: `[propext, Classical.choice, Quot.sound]`。
R2の同一Strict出力をR4で再利用（Strict再走なし）。
.olean SHA-256 `75caf1defec574383ffc0533815b792723dcbf5b035627c85fd4ee29f24e9a45`。
