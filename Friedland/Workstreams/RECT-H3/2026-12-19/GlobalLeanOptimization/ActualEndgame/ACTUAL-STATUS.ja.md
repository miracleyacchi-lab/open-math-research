# 第4版・実出口追試（2026-12-19 JST）

既存の設計・検証済み宣言は保持した。新しい公式提出・担当変更はしていない。以下で「実データ」は数値・配置・既存importを実際に渡したことを指し、「無条件出口」とは区別する。

| 領域 | この追試で通った事実 | まだ供給していないもの |
|---|---|---|
| early | 元の `MatchingSliceLocal104 → MatchingSliceGeometry104 → EarlyDiagonal127` を修正なしで厳格Leanと独立カーネル再生。 `early_example_14_65_77` は **無条件 `GridSpan 14 65 77`**、かつ E>L。 `child_after_even_diagonal_actual` は元の子のCapを維持して偶数対角既知域を除外する。 | 奇数対角や第三ギャップの未処理部分を覆う定理ではない。 |
| PROJECTIVE | (25,100,500) は E=493>300 で PROJECTIVE の数値領域に入り、原典の有理箱のタグも projective。 k=7、q_j=5、d=5、delta=16。99本のcut合計は495/1584/1584、需要は36/540/576。全除外添字で `CapacityP` を供給し実108→142入口まで厳格Lean＋独立カーネル。旧 (25,100,1437) は E=197≤300 のため低欠損の接続試験であって PROJECTIVE 行の代表ではない。 `marked_rank_lt_of_no_literal_span` は literal Jacobian を丸ごと再添字して、同じ基点で無条件の rank 上界と SpanAt 否定の下で厳密不等式を渡せる。 | 142の実importを再生し、代表実点で `exists_max_actual_rank141` と大域階数・実旗を接続する試験。143は静的実旗だけでなく、同じ実記録上の微分と費用が必要。 |
| CENTERED | **(25,77,159) の25/25受信先**で、元の全maskから容量と支払いが厳格Lean合格。全受信先に量化した `CenteredRawArithmeticFinal.fullRowPass`・`allDemand` も厳格Lean＋独立カーネル。集約の replay と、全25 importの個別独立 replay は区別する。 | **無条件の `exactGrid_25_77_159` に到達済み。** 実 `CenteredMaskWeight`・`Plan.paint` と定義的に一致し、支払いのList和をFinset和に変換して `Plan.grid_of_numerical_masks` を適用。Hall・positive、他のpaired形式へは別の証明。 |
| CORE_FANS | 実558/629の因子化の出力に、同じ残差式を満たす任意の物理共変量を同じ商の値へ戻す式を追加。 `CoreFanFactorReadback` は両検証済み。615から実フレームの像を同定する補題と、595で行列化・階数保存する補題も両検証済み。 | 615の未調整列から624の正規化列への同じ所有者内の線形結合を使い、620の接線式と626の所有セル消去を同時に596へ渡す。ここは未結合。 |
| ElevenCore | `eleven_actual_upper_scalar_packet` は `Strict 11 b c`、b≥70、2L≤c+5、3b<Eから実欠損Eの高さ条件と三つの数値比較を供給。厳格Lean＋独立カーネル。元の上側算術の証明本体を再利用し、追加の臨界仮定を残さない。 | 47積・3予備行・4スロットの既存記録と561の実商を同一点で繋ぐファイバー上界。CORE_FANSの幅600や5スロットの仮定は使わない。 |
| BRAID | `separated_core_rank` は一つの射影配置で通常列と実際の正規化差分列が独立になることを厳格Lean＋独立カーネル。固定テーブルでは (25,100,185) の25受信先がその分離型数値条件。 | 物理Jから正規化列を読むLaurent行操作と他のスロットの統合。q=1とparking付きq≥2は別で、三形式のGridSpanは未証明。 |
| 狭幅3欄 | 実4 import置換の依存再生を再開し、`MidSplitPermData0/1` の実有限証明書を新規コンパイル。 | 実4 import置換と狭幅3欄および `MiddleFinal28`。元の条件付き合成だけで完了とはしない。 |
| smallDeficit・firstAxes・largeFirst・smallWide・UPPER47 | 既存の短軸・幅・境界・低欠損・費用比較の入口を維持。各領域で既知出口の仮定を先に確認し、原証明の利用可能な分岐は短縮案を待たない。 | 今回これらの全領域を新規に閉じたわけではない。なお従来の長い SmallDeficit87 のimport全体を新規に組み直すより、c>Lを既に知る行では短軸側を経由しない形が小さい。 |
| outer | 元の 56→57→58→59 の実importを厳格Lean・独立カーネルで再生。 `ownerKernelFrame_exact` は実評価Aの核から `P` を構成し、AP=0と核全体の張りを同じ定理で供給。 | 数値領域の同じ実配置から、各受信先の物理評価と左関係なしを供給する部分。 |

## 28,335形式の輸送サイズ実測
元の `centered.py` のpaired全28,335形式を列挙し、各packetのtailとmaskだけを幅付きvarintで符号化。探索の最適性や順列を証明書に含めない。列挙と符号化61.299秒、可逆展開と元のテキストハッシュの照合を含む処理5.054秒、Pythonピーク78,848 KiB。バイナリ10,966,837バイト、zlib圧縮2,141,802バイト、最大行896バイト。元のテキストのSHA256を完全に再現した。これは**輸送データ量とPython演算の実測**であり、Leanの全形式での検証時間や提出証明容量ではない。実構成は、バイナリを証明として信頼せず、既存のmask用checkerで展開した行を受理してから Plan に渡す。

## 検証上の区別
厳格Leanは `-DwarningAsError=true -j1 -M3350`、再生は `leanchecker -v`。メモリ上限は引き上げなかった。実importの途中には、以前から草稿だった `ProjectiveStackOpen141` の有限和の簡約が通っていなかった箇所があった。添字を同じ所有者の場合とその他に分ける小修正を試し、定理の主張と行列構成を変更しない。差分検証は下記のログと区別する。

## CENTERED の無条件出口の再検証

`CenteredPlanBridgeAudit.lean.txt` の SHA-256 は ab5b6c919ecc030a1b6d31fdba025d0483fabbf4dcadc5b49a6ab3b5bd9c5f48。最初の成功時は厳格 2.557秒（3,068,960 KiB）、独立 3.482秒（2,658,156 KiB）。独立再試行でも標準三公理のみ。25の算術モジュールの厳格コンパイル時間合計113.860秒（ロック待ちと独立replayは除外）、最大2,064,016 KiB。57の元ソースの依存は別。再現には既存 `ExitConnections` の数値base・guard・完成済み検査器と、今回の `CENTERED-MODULE-ORDER.tsv` / `CENTERED-ARCHIVE-SHA256SUMS`、訂正版の `reproduce_centered_receipts_checked.py` を使う。

## PROJECTIVE の 141/143 接続で小さく解消した点
- `ProjectiveStackOpen141.repaired` は古い草稿の `pairReadout_mulVec141` を、有限和の同一所有者とそれ以外の二枝で証明。可換な積の順番だけ揃え、不要なセクション引数を落とした。実importで厳格Lean・独立カーネル通過。この後の `ProjectiveTangentOpen141` 以降は元ソースを再生した。
- `ProjectiveContactSupportSplit` は142と同じ余法線・放射商で143の `hSplit` を供給。低階数なら既存の P=Z、高階数なら既存の `actual_quotient_support_rank140` と行列階数上界から `finrank P=c`。厳格Lean＋独立カーネル通過。実記録の微分 `dP`、弧の供給 `hArc/hPaths`、費用の等式はこの定理からは出ない。

## 142本体の実import再生
前回の分離試験ではなく、実際の `ProjectiveDescendedContact142` を末端として、141の実行列・開条件、既存の `ProjectiveClearedRecordOpen142`、回収できなかったフレームの代替、既存の記録証人・接触旗の実importを順に再生した。末端の `actual_projective_descended_contact_dense142` は厳格Lean・独立カーネルで合格。元のフレームを回収したわけではない。数値条件は前述の代表形式で別途供給。142の型が通ったことで143の同一記録の微分や費用まで自動的に証明されたわけではない。

`HigherFlagMovement142` と `HigherSameRealizedCharge143` の元ソース自体も、上記の実142をimportして厳格Lean・独立カーネルに合格した。これは143の構成済みの定理を利用可能にしたという意味で、代表形式に対する記録微分・費用仮定を全て供給したという意味ではない。
