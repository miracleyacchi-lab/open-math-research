## HIGHER, 17:03 — 同じ実商から原 raw GS まで

16:24の固定成果を上書き・再検証していない。以下は新規 strict/K
（Lean 4.33.1、-j1 -M3350、各strict22秒、標準3公理）：

* `higher_actual_gauge_normal1703`:
  物理保持記録への固定可逆水平ゲージで、垂直と交差セルは
  文字通り不変、さらに各マークの保持法線核 **そのもの** が
  不変。strict2.592秒/2,426,472 KiB、K4.530秒/2,102,904 KiB。
* `higher_actual_joined_raw_cells1703`:
  同じスカラー・core結合商を元の対座標（単一の `Φ`）に置き、
  全水平・垂直・交差セルの評価をひとつの等式で読む。
  strict3.700秒/2,793,384 KiB、K4.465秒/2,444,732 KiB。
* `RectangularH3.SharedSpine.Literal.higher_actual_raw_GS1703`:
  特殊化 (x,y) における実 `rawPairNormalConstraint` の
  完全核フレーム (F_i) と、共通行列 (C) での
  `eval (fun t => (C * F t.1) t.2.1 t.2.2) Q ≠ 0` から、
  元 `vars` 環の非零 GS を実際に構成。
  `actual_reference_pivots_from_kernel_frame` と
  `case3a_raw_rank_ceiling` と
  `actual_schubert_guard_of_physical_raw_reference` を消費し、
  half-width/hHalf は要求しない。strict3.237秒/2,435,216 KiB、
  K4.260秒/2,101,760 KiB。

現在は実数値の固定配置に関する別証人を生成する段階でなく、
HIGHER.md §3 の「同じ物理アンカーでの一般スカラー延長」を
元ラベルの基底・保有層・raw chartに結ぶ段階。GS定理の合格は、
まだ実スカラー点の `hHit` と元の基底が全く同じ配置で同時に
供給されたことを意味しない。`actual_case3a_formula4_at_native_point`
へ渡す、第三軸の同一最大点での共通radical/局所外側小行列と
全ての flag 次元の統合も新規には合格していない。従って
無条件GridSpan・公式残存域からの新規除外とも0。

* `higher_actual_normalized_owner_basis1703`:
  原所有者全体を `Fin k ⊕ I`（印とその補集合）の一つの
  行全単射 e で正規化し、G,Cの行和と同一の写像になることを
  証明。商の全射性、全核基底、元印の純積、その他の全純積を
  同一写像の核へ輸送する。座標の都合で核基底や元配置を
  選び直さない。e は元 `marks` の像とその補集合を
  `Equiv.ofInjective` と `Equiv.Set.sumCompl` で組み立てる。
  strict4.143秒/2,785,500 KiB、K4.493秒/2,434,768 KiB。

* `higher_actual_joined_raw_roster1703`:
  真正,同じ結合核基底の全純積を `Fin r` の実 raw
  rosterへ戻す。寸法から r をrank-nullityで供給し、
  (radialSpan=\ker Φ)、Φ全射、元印の両軸の標準形を
  **同一**の (x,y,mk,Φ) で供給。strict4.005秒/2,800,316
  KiB、K4.619秒/2,450,172 KiB。

* `higher_actual_slot_hit_joins1703`:
  16:24のスカラー非零処方を実消費し、そこに出た z だけで
  元ラベルの各予備行 `(Fin(m s),Fin 3)` を運ぶ。
  実負荷の係数等式により、その同じ C に対して
  「指定 scalar fibre の非零」と「印を保つ全純積核基底」を
  同時に供給する。G は元の全所有者行を文字通り保つ。
  strict4.123秒/2,802,380 KiB、K4.856秒/2,444,544 KiB。

固定コアの実入力を供給する次の型：
* HIGHER.md §3のh=3、p₀=3+2(k−3) を用い、最初の3行は
  実L,R,M。 `higher_actual_third_owner_initial1445` の共通分解、
  `higher_fixed_p_from_selected_record1422` の実射影を適用。
  固定Pに揃える対象は最初の二私有行を除く。実 c を選んだ後、
  変更行の二係数を `higher_actual_owner_iteration1312` の A,B
  として読み、途中行を右端印と混同しない。
* その出力 `higherOwnerRows (Fin 3) (k-3)` の各 trailing
  印はそれぞれの右辺終点であり、step1の中間行ではない。
  古い印は `higherOwnerKeep` を通す。p₀の同一有限集合上で
  元スカラー対角・補完・所有者番号・供与3行を選ぶ。
* 凍結 `higher_retained_schubert_reach1139` を exact hRead として
  呼び、最終静的障害Qのための 2k+E<2L、E=L+f と
  同じカルテシアンラベル数から必要な hL を供給する。
  明示のスロット化だけで一般支配性を主張しない。
* 最大点ではPを `originalNormalMatrix` の同一 rank/nullity
  chart、G₀を最大法線階数ガードとして保つ。raw GSを
  `actual_case3a_common_radical_guard` と
  `actual_selected_case3a_schubert_point` へ一度だけ渡し、
  その同じ点で `actual_case3a_formula4_at_native_point` の
  hPivot,hW,hMaxW,hOut,hV,hRad,hE,hν,hσ を読む。
  t=0/no-discount に可動Z微分を戻さない。

* `higher_actual_gauged_raw_reference1703`:
  上の同一結合商の保持セル等式、水平ゲージの核不変性、
  正規化印の原radial基底をすべて消費する。
  実保持記録での P 非零と既存 hRead を用い、Nの像の次元は
  保持行数≤LとE=L+fから f の下限を出して単射性も供給。
  この同じ実 x,y,mk で `higher_retained_normal_same_raw_reference1139`
  を実適用して、元の `rawPairNormalConstraint` の
  核フレーム (A_i) と実Qの非消滅を返す。
  strict3.966秒/2,806,168 KiB、K4.589秒/2,447,288 KiB。

検証時間は各実モジュールの成功strict・独立のみ（ロック、生成、
型修正の失敗は含めない）。上記7件時点で strict25.766秒＋独立
31.812秒。ソース全文・受理オブジェクト・原ログと
SHA256SUMS は Verified。試行中のエラーは Diagnostic に分離。

`HigherActualCoreFibreRawGS1703` は以上の7部品すべてを実消費し、
指定した物理コアの scalar fibre から直接 raw GS と同じ全体
の対・radial次元ガードを構成する合成候補。原型R1は strict
22.113秒（2,822,552 KiB）で打切り、独立未実施。
未検証ソースは Pending に分離。元の物理点へ条件を
追加して失敗を回避したものではない。
R2の診断追加版も strict22.084秒（2,821,244 KiB）で停止、
独立未実施。メモリ例外ではない。次回は同じ合成ファイルを
再走せず、実スカラー/基底→元raw frame・そのframe→GS/GD
という既受理境界のうち、前者での巨大な型の展開を小さな
宣言の境界で明示的に畳み、strictの段階を分離する。
