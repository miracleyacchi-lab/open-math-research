# X.2 実拘束 cofactor chart / 1444

1419の既受理 part は再実行していない。狙いは同一の元ラベルと同一の
ambient owner 係数空間を実際に利用する hInv。以下の受理は常に .accepted と
ACCEPTANCE.tsv を基準とする。全ソースの存在は証明済みを意味しない。

- Frame: 原 W、分母払い Dstar·W′、同じ Out 前像内の補完 ROut、全補空間
  RRest を一つの source frame に置く。ROut を独立な Own の source/target として
  混ぜない。この同じ全 Out block に一つの Out 荷重係数群を使う。
- Orbit: W と out 補完・全補完の物理行、slope を元 basic 置換で同時に動かす。
  WP係数は固定、元 star は非basic で不動、三つの Target 係数群を同じ
  determinant 逆数倍。固定された target generators を変更せず元 J を厳密に読戻す。
- Assignment/Native: 一つの変数型 Ω ⊕ Σg owner slot を明示。ambient Ω は
  恒等に保持する。slope、speed、z など原 labels を移す。物理 y は自由変数でなく
  同じ cofactor frame の実列。WP/WC は同じ W に係数を掛けた frame。
- Guard: 物理 NativePivotGuard と NativeKernelCondition、源det、星分母を
  残して同一 chart の relabel closure を証明する設計。Hall の選んだ minor を
  識別子付きで Guard に入れない。hInv の closure と非空性は区別する。
- Poly/Origin/PolynomialGuard: 同じ Ω と owner slots に置いた分母払い
  多項式 evaluated origin が field-level Native chart と成分一致する出口。
- Admission: fixed physical Src/marked site を変えず、真の同一 cotype x 上の
  Next/Out/Own 行列から target coefficient slots のみ充填して原 J に戻す。
- Preimage/Kernel: 元 two intersections の disjoint から W と元 Out kernel
  が disjoint。構成済み cofactor frame の Next kernel は指定源列を含み、
  真の交差次元一致と owner injectivity が取れれば等号。

未閉鎖の本質：同じ全所有者データによる Guard の非空 principal open、
式(78) H0・Hall の各原 witness が一つの chart に実際に入ることと対応する
物理 pivot/範囲証明、同一評価点での真の M,d,L と η→θ→δ への全読戻し。
現時点で無条件 GridSpan・公式除外の主張はない。

受理済み Kernel: RectangularH3.X2.x2_cotype_forced_native_kernel1444。
指定 source 列の対応 target 列が真の Next に属し、実行列 T*S.adjugate が
単射、指定 source 列の span の次元が range(T*S.adjugate)∩Next の次元に
等しいなら、(Next.mkQ.comp (T*S.adjugate).mulVecLin).ker はその span と等しい。
J*S=det(S)·T を成分の所属に使い、次元は同じ物理行列の像で比較。
元の実標点・真の次元条件・同時非零性自体を無条件で証明したものではない。

受理済み Frame: RectangularH3.X2.x2_full_out_source_action1444。
同じ W·WP 特別列・Out 実補完・全補空間を同じ物理行 π⁻¹ で一体として移す。
実行列を置換したものと、全 source パラメータを同じ π で置換して作る実行列は
成分ごとに厳密に一致。source=8dc1813d07a494b4c075c8cdce0542dc0ba23b5242acb76935cf4ebbc3b7efdc、
object=b8c6363e0c1dcda0d49a151478e2a8e31d757b9ab9cd15ba111a780b35e181c4。
受理済み Orbit: RectangularH3.X2.x2_cotype_full_out_orbit1444。
真の Out 補完を含む S および三 target bank の元ラベル同変。
S' = S.submatrix π⁻¹ id、S.det ≠ 0 → S'.det ≠ 0、J'=J.submatrix id π⁻¹。
受理済み Assignment: RectangularH3.X2.x2_cotype_owner_assignment_action1444。
自由な第二座標 y を新設せず具体的な owner variable slot の再評価からこの作用を実現。
余因子の係数変更は単一の det(Pπ)⁻¹ 倍。元 W, WP, WC 係数、非basic の扱いを
文字通り固定して元の record へ戻る作用を定義。
