# FIVECORE → LOWDEFICIT THIRD: 同一印・交差セル
原文: WIDTHFREE_SECOND.md §§1、2、3.1、3.2、HIGHER.md §3、THIRD.md §2、ROW3.md §3 Exit A。
既合格の固定10件・一般コア・同一枠共同処方を再検証しない。

- FiveCoreJointCellNormalize.joint_cell_normalization: 元の一つの変換は scalar 空間全体を点ごとに固定。正逆とも選択域を保存し、元の core 専用セルの scalar 像だけを消す。条件は各印の scalar 域から共通 D_s への全射。
- FiveCoreScalarLocalPivots.common_marked_scalar_local_pivots: 元セルの一つの係数表を用い、各印の指定 pivot minor の非零開を交叉。対角の列は全て零。
- FiveCoreLiteralScalarCells.literalScalarLocalPivot: 非対角の元セル (選択列の a−1、選択行の k−1) から pivot を選ぶ。THIRD の条件 t≤a+k−2 をここで消費。交差セルの両所属を複製しない。
- FiveCoreFixedDiagonalLoad.fixed_diagonal_common_load: 固定対角印と他の scalar 積が共同で独立なら、一つの C が対角を零に保ち、全ての他の積への値を実現。交差セルは一つの入力ベクトルなので C も一つ。
- 既K FiveCoreActualIndependentPrescription / FiveCoreReserveProductIndependence は今回も固定。後者の dim 条件は元の x⊗y の個数・全射から接続が必要。

残件: WIDTHFREE_SECOND §3.1 の一般 ψ に対する実横断核基底（固定全印、一般化後も基底、各非印に指定 x_j＝1、各 spare の T 以下）、そこから同じ C/ψ/コアの全独立 rank-one marks と一般記録を供給し、同じ接触記録から GridSpan を導出。これは当段階の Lean 未供給で、原文 §3.1 には根の一交換、横断性、一般化、容量付き選択の証明手順がある。無条件 GridSpan の成立とは区別。

各状態は logs/<module>.strict、.kernel と、src/<module>.lean の sha256 と一致する .accepted を照合。依存の既合格分は再検証しない。共有 lean.lock・既定メモリ条件を使う。
