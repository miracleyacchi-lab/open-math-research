# HIGHER sqrt/no-discount: 実消費側から逆算

`SharedSpineCase3aFormula4AtNativePoint.lean` の `actual_case3a_formula4_at_native_point` は hSchubert : k*(m+j)*s ≤ p*H の**数値命題**を消費する。他に同一最大点の hPivot/hMax/hMaxNormal/hp/hOut/hW/hMaxW、pair/radical 次元、quotient と moving-arm corank の実入力が残る。平方根・無割引枝に独立可動Z微分は不要。

従来 `actual_case3a_schubert_at_literal_support` の `reach` は任意の非零 Q に対する原座標実点を要求するが、下流 `schubert_count_from_same_support_readback` は予算違反を仮定し `schubert_common_normal_incidence_uniform` が選ぶ**一つの Q**にしか使わない。強い全記録支配性を別に実装する必要はない。最大点の他仮定を供給できたら、hSchubert なら静的式(4)と既合格平方根算術が矛盾するので予算違反を得て、そこで選ばれる Q を対象にする。

必要な実構成は同一点の x,y,z,N、rank(rawNormal N)=p、quotient次元E、全ラベルでのpair像次元Lとrestriction rank w、選択ラベルの literal raw normal kernel のフレーム A と一つの共通座標行列 C。選ばれた Q の eval(C*A) ≠ 0 と最大点・outside条件を同じraw点で得る。根基・接触次元やスロット予算を代替の抽象記録から流用しない。

個々の私有標的は固定P0で root+L A+R B に戻ることが既合格。全順序ラベルの繰り返しappend後、原座標のスカラー三スロットと共有セル、同じradial核と合流するところが次。固定minorのraw置換と上記1つのQの同時非零性は未供給。無条件GridSpan、公式除外なし。

`RectangularH3.SharedSpine.higher_static_core_obstruction1312` が strict 3.027秒（2,496,168 KiB）、独立3.279秒（2,171,344 KiB）で受理。標準3公理。厳密な予算違反の下で真正な同一支持記録すべてを消す非零 Q 1本を返す。実点での非消滅はまだ証明していない。

`RectangularH3.LowDeficit.higher_actual_owner_iteration1312` R5 が受理。固定 F/root/left/right と全所有者の実差分 A,B を入力し、全 n 所有者を同じ順序付き物理行表に足し、初期純積核基底から全行の純積核基底を構成。行表の追加は旧ラベルを Sum.inl∘Sum.inl に埋め、元の root/left/right の物理写像を保持。Strict 2.578秒 / 2,778,704 KiB、独立3.493秒 / 2,428,508 KiB、標準3公理。両辺の単純スペクトルは入力であり、真正raw 上での同時非零化・スカラー予約行との合流は未供給。
