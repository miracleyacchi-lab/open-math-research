# 証拠索引・再現方法

この索引は「検証済み」「計算再生」「ソースあり」を区別する。本文の再実装候補は未実装。`counts.py` は標点や接行列を一切計算しない。

## ソースの照合

`python inventory.py` を研究リポジトリで実行すると、公開6スナップショットの RECT-H3 以下を Git blob 単位で数える。 `--list > inventory.tsv` で各 path・blob・版を再現可能。分類は拡張子等に依存し、検証ステータスの検出ではない。

| 公開スナップショット | 全パス | Lean | ログ・台帳候補 | 論文・Markdown |
|---|---:|---:|---:|---:|
| main c47b148d | 12,300 | 2,259 | 3,701 | 2,050 |
| foundations 9445f2db | 2,144 | 0 | 368 | 966 |
| non-equality 250ff5bd | 374 | 0 | 18 | 207 |
| wave36 d3679501 | 23,202 | 5,463 | 8,041 | 3,008 |
| eleven 44444ad2 | 17,445 | 3,862 | 5,323 | 2,587 |
| item4 32066b27 | 24,549 | 6,800 | 8,043 | 3,012 |

この6版で Lean blob は重複除去後 6,260、ログ候補7,391、紙面／Markdown2,749。すべての中身を人間同等に読んだという主張ではない。調査時点で公開 branch ref は15件、研究リポジトリから見えた pull head は #1（Lean 検証安定化、H3受理ではない）。公式側の PR #186426/#255100 は別リポジトリ。履歴の統計は浅い clone を全履歴と見なさない。

## 既存の再利用終端と受理条件
場所は RECT-H3 相対。各入口は Lean 宣言名に加え source pin、対象命題、実際に記録された replay の範囲をセットで扱う。

| 種類 | 端点・ソース | 対応ログ・重要制約 |
|---|---|---|
| K | `2026-12-16/paper/LeanWave29/Terminal/Middle/TerminalReplay/MiddleFinal28.lean` | TerminalReplay の Lean/leanchecker。31.38秒の再生は旧10欄との同値のみ。 |
| K | `2026-12-17/PaperProofFromH3-LeanOrder/Order/PaperOrder126.lean` | 同名 kernel log/stats。10 残余への同値のみ。 |
| K | `2026-12-17/PaperProofFromH3-LeanImplementation/Early/ReferenceExclusionsSlim136.lean` | 同名 kernel log と固定抽出。公式 PR と混ぜない。 |
| K | `2026-12-16/paper/LeanWave26/Addendum/Mid/SmallLower/MidLowerResult.lean` | `MidLowerResult.log` と `IndependentReplay/lower-kernel.log`。 |
| K | `2026-12-16/paper/LeanWave28/Results/Mid/Upper34Seventh/NarrowFinal28.lean` | `NarrowFinal28.log`、Wave29 terminal 合成。 `Upper34CompleteScopes.log` の数字だけに依存しない。 |
| K | `2026-12-16/paper/LeanWave28/MiddleClosure/Mid/Upper35Assembly` | `Upper35TerminalReplay/U35ReplayU35Final.log`。 |
| K | `2026-12-16/paper/LeanWave36/Final/Four/FourPairClose36/PairComplete36.lean` | `FourPairCloseReplay36 … PairComplete36.kernel.log`。a=4 全域。 |
| K | `2026-12-17/PaperProofFromH3-LeanRound127/Early/EarlyDiagonal127.lean` / `EarlyScope127` | kernel log。偶数側。早期一般ではない。 |
| K | `2026-12-17/LeanWave109/ThirdGapUnified/ThirdUnified109.lean` と `LeanWave110/ThirdGapWingAOP/ThirdWingGate110.lean` | 8,094＋125 の実格子証人と再生。別 Wing を採用する場合に再加算しない。 |
| K | `2026-12-16/paper/LeanWave27/Results/Low/ElevenAllShort/ElevenAllShort27.lean` | ElevenAllShortKernel は端点の独立再生。ElevenCoreの上側とは異なる。 |
| K | `2026-12-16/paper/LeanWave36/Final/Large/aspect-terminal/AspectTerminal36.lean` | `aspect-terminal-replay/AspectTerminal36-replay.log`。16≤K,16K≤a,L≤2K² 等の仮定を保つ。 |
| L/K混在 | `2026-12-16/paper/LeanWave39/Short`、`2026-12-17/LeanWave41/Early/checked-PairWingLight39` | a≤12 短軸の帯、13≤a≤24,b≤64 の early。合成グラフ全体の clean K は未主張。 |
| L | `2026-12-17/LeanWave41/Long/mixed-terminal/MixedTerminal40.lean` | balanced_grid40, tall_layers40。全域 largeFirst ではない。 |
| K局所 | `2026-12-18/PaperProofFromH3-ExactChart/Checked/ProjectiveDescendedContact142.lean` | 同名 kernel log。hDense が入力。 |
| K試験点 | `2026-12-18/PaperProofFromH3-Reuse146/…/CenteredTightFinal146.lean` および `…/PaperProofFromH3-Row4{PilotComplete,Grid1776147,Grid1678139,…}` | centered (25,25,89) と個別 paired。受信先局所 log と真の GridSpan 端点を区別。 |
| K局所 | `2026-12-19/Lean-Item4-Checkpoint/VERIFIED-ENTRYPOINTS` と `VERIFIED-SOURCE-SHA256` | 624・626・629 の status/sha。CORE_FANS の終端に actualCharge を供給していない。 |
| S | `2026-12-18/ElevenCore` at 44444ad2 | 206 Lean ファイル、18最小小行列証明書。ディレクトリに当該 K ログなし。 |
| M/Cnum | `2026-12-17/PaperProofFromH3-LargeAxis/MiddleAxes/REPLAY_STATUS.txt` と Integrated/Axes25To47 | BRAID, UPPER47, CENTERED の有限算術、記録の同一性と全域 Lean を区別。 |

## 数値表の追試

`python counts.py`。strict のみ、early→E≤3b→lower/upper の順で数え、全スコープでの右端（c+1 が strict 上限か、R が変わる）と同一領域内のキー数を別々に出力。middle の upper34 / upper35 はスクリプト上の幅で分けた出力名に過ぎず、両方の数を合計して本文の upper47 を得る。3,108,036 形式、1,699,694キー。全 V との交差を集計するコードではない。

## 次回照合時の昇格条件

1. 端点の Lean 型と U 上の前提を写し、同名の旧コピーを Git blob で区別。
2. 前提に任意 `hActual`, `hDense`, `hReceiver` があれば、満たす終端が存在しない限り V へ入れない。真の証人を満たす引数だけを登録。
3. 現在の pin で strict と leanchecker を別に通す。または固定 K 記録に結び付け、統合側の source pin が同じことを調べる。
4. 既に V に入った点の同ランク射影閉包にも重複しないか確認し、残存マニフェストを更新。Cnum、B、D の混在した帳票は進捗割合に変換しない。
