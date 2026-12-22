# 長方形H3・2026-12-22 13:28 JST 継続
基準 847c9790cfc6022be0ddf6176d8a86cbde808412。研究ブランチの先頭は開始時に固定Gitで照合。第4版、統合稿、V24、既受理物を変更していない。公式提出・PR・CI設定変更なし。

**公式根はP37のまま。新規公式除外0件、新規の無条件領域GridSpanなし。** 正確な型は
RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203
である。Ends は元の Strict ∧ Scope ∧ Cap 上の GridSpan、afterHit は祖先の Scope と Cap を保持する。

## D2とG9を直接消費する証明
RectangularH3.Backwards107.official_consume_d2_or_g9_even_wide_1328 {P : Scope}
  (hP : H3Exact ↔ Ends P) : H3Exact ↔ Ends (afterHit P d2OrG9EvenWideHit1300)
はStrict・独立・公理監査合格。既受理 Valid と元の afterHit_iff/all_iff_ends のみで証明。二段切断版も既受理同一性で通過。第2欠損空性は同じ点の祖先Capを membership から取り出し、追加の Cap 仮定を置かない。そちらはP37の第2欠損分類器の順方向を別途消費する。両方ともP37の実供給前の証明である。
厳格3.711秒・2,789,396 KiB、監査3.141秒・2,768,180 KiB、独立7.804秒・2,458,608 KiB。ソースは Verified/Relink/P37ConsumeBothWitnesses1328.lean。既受理三定理の再計算なし。

## 原P38と直接経路
OfficialReplay/ROUTE-1328.ja.md。一般直接経路は中間P38を省くが、別Scopeと元387が12公開名を重複生成する。原P37の復元時には、原P38三宣言を別に実検証し、その次に元Scopeを共有するG9の証人を使う方が混在しない。元と別配線を同名で置換しない。Original P37/P38および新公式cutは今ターン未起動。よって型失敗・OOM・数学的不成立を観測したわけではない。17原先端の逆到達は OfficialReplay/P37-REVERSE-FRONTIER.tsv。
- 旧固定Pの地元閉包を復元し、旧オブジェクトSHAとの一致を確認。
- 387 の A19B0・A29B0 は既受理子のハッシュ照合と原名の再結合のみ。A24B1の未回収3行・集約は原Gitソース／旧受理／新受理を対応させ、全て旧バイト一致。集約・分類器・closed・cutをつなぐ全域復元は未完。元 ThirdFiniteOverlapRecovered ピンは変更なし。A27B0の6葉と集約も末尾で原バイト一致の新規Strict/K受理。未復元は101→92行、14→12集約（A19/A29は重複計上しない）。
- HIGHER/FIVECORE別配線は JoinedKernel/RecordLoads/TwoContact/Anchored/Scalar/Open の必要消費を進めた。同一商読戻し、固定所有者、非零の証人、必要な単射性・像一致を要求する実anchor。次段の17候補は実装準備のみ。Audit/HIGHER-1328.ja.md、OfficialReplay/FINAL-RELINK-PLAN.tsv。

## 中央X.2・G9・残存13葉
- X.2：非公開参照を修理した元ラベル共通ρ、元所有者の一つの物理表、W内の補空間WC、固定pairフレームと余因子読戻しを受理。V24 §8.51 の紙面条件どおり、例外所有者もK個で飽和すれば、全例外ラベル数を課金せずにHall下界を得る。actual_rado_K_cut1328 はその下界を実消費し、同じ core・y・傾きと元ラベルを保つ。単一の許容rawチャート・固定pivot hInv・各所有者の実飽和・同じ M,d,L の h0/hRead は未完成。長枝／正次元／w=0／r=0 を一括で閉じていない。690,042,704組の列挙なし。
- 奇数G9：P/Qの両側の実スライス零と、両側零から一つの元行列が全射になる消費を検証。Pの一括22秒停止は正規化と物理footの成分読戻しに分割して解消。原binの履歴費用と両側hRank、特殊ドナー／全受信先hLocalを同一rawに載せる非零積は未完。奇数個の通常bin、混合、対、小tは別。偶数純広幅既受理物は再検証していない。
- CENTERED (25,76,157;1166)：Strict、centered、rank1166/1169、Pencil/Matching/Spareの関連数値条件を検証。祖先58切断は原ソース監査、P37所属のLean定理は未起動、旧端点.oleanは未回収。13葉の完全閉鎖なし。Audit/P37-RESIDUAL-13-DELTA-1328.ja.md。

## 検証条件と再開
Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6)、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。
厳格 -j1 -M3350 -DwarningAsError=true、厳格と監査は各22秒、独立 leanchecker -v 17秒、単一ロック、MemAvailable 4450000 KiB床。許容公理 propext / Classical.choice / Quot.sound のみ。新規合格、型・linter停止、資源停止、先端未復元による未起動を区別。
各ソース／olean／厳格ログ／独立ログの SHA-256 と純実測は METRICS.tsv、個別封印と分割SHAは CHECKPOINTS.tsv / Seals、キュー結果は Operations/TICKET-STATUS.json。OfficialReplay/NEXT.ja.md が次の順序。CIは管理者・課金未確認のため起動していない。公式提出なし。

## 末尾で追加受理した実入力
- RectangularH3.X2.x2_original_all_owner_incidence1328：原 Ui 群・隣接・送り先の固定物理交差に対して一つの元 y 表を選び、各所有者で (77) と WC の単射、および次フレームの相殺を同時に供給する。厳格5.652秒／3,151,808 KiB、監査4.846秒、独立13.299秒／2,710,472 KiB、標準3公理。ソース SHA256 1f58f7ce74d01e675b2769194ff3263f1af53cae37004d8f0587a06488d7ebc4、olean SHA256 802545d2ba0127f288fe0555baec04426bfff2a12f454b54035997b3b7e1818a。物理交差・次元・基底の仮定を持つ。全Hall・rank-open・h0・hReadとは別。
- RectangularH3.X2.actual_rado_K_cut1328：厳格2.416秒、独立5.331秒。各活動所有者の一つの飽和K集合、同一H0を使う個数プロファイル、容量予算、除外所有者の容量0が前提。既受理物の消費による同一元ラベル上の第三座標選択であり、新たな無条件領域定理ではない。
- RectangularH3.ThirdG9.g9_odd_bridge_literal_tests1300：同じ物理共有橋・同じα/β collapseで両向き交差と両側速度の4実テストを供給。厳格3.664秒、独立7.770秒、標準3公理。正規化rankや全局所幾何をこの結果からは推論しない。条件と完全型は Verified/G9 および Audit/G9-1328.md。
- RectangularH3.X2.literal_exceptional_saturated_K_set1328：元ラベルの例外像が既に飽和する場合、次元上限の下で元からK本を選び直して同じ自由第三方向の生成を保つ。Strict/K受理（K 5.170秒）。元の全受け手で例外像が実際に飽和する証人は未供給。原ラベルの紙面ロスター自動代入と質量特化の補助は未受理。候補源や型／作法エラーを合格扱いしない。

実測集計（RUN-METRICS.txt）：54新規ペア受理、純Strict 252.399秒、監査122.336秒、純K357.543秒。Strict/Kピーク3,226,744／2,784,800 KiB。全ディスパッチのロック保持815.480秒、入場前ロック待ちイベント和3.542秒（壁時計とは別）。未起動55、事前入力不整合12、実行後未受理16。計数は進捗率ではない。
