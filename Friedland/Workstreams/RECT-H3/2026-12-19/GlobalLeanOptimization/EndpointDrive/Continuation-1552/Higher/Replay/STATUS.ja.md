# HIGHER 1552: 原水平行と実スカラーの合流

- higher_actual_spare_scalar_join1552：受理済み全spareの純積水平核を再証明せず、元slot・owner対応を消費して同じ商で scalar C を元荷重から構成する。既合格 higher_t0_same_quotient_kernel_basis の hslot/hload を供給し、同一 x による ((x⊗u),(x⊗y)) の完全核基底を得る。Strict 5.480秒 / 2,778,864KiB、K 3.958秒 / 2,430,760KiB、許容3公理。
- higher_actual_joined_quotient_onto1552：元の実水平coreの全射性はここで保持される。元追加入力のspare/scalar各成分を0に取って同じ像を得る。Strict 2.846秒 / 2,771,604KiB、K 3.881秒 / 2,430,036KiB、許容3公理。

未供給：原の共同Schubert記録多項式を固定ゲージ・同じアンカー上でスカラーに特殊化し、非零となる実変数を選択。その変数の C がこの joined quotient の元荷重 C と同じ値であること。元基底で選ばれた印は基底構成中には保持されるが現出口の型からはその標識付き埋込をまだ公開していない。これを元の Fin r roster と共に raw readback、native最大点、静的Formula4へつなぐ。無条件GridSpan/公式除外なし。

higher_actual_slot_fibres1552 R2：選んだ元spare s に対応する物理割当の fiber × Fin 3 が、もとの T≤B/3 によって幅 Fin B に単射。固定済み higherT0PhysicalSlot1331 の同一行の第二成分を利用しており、ラベルの再割当をしない。Strict 3.025秒 / 3,338,592KiB、K 4.503秒 / 2,946,108KiB、標準3公理。R1は frozen reserve oleanの検索path不足（h3-higher-2348/obj を旧 accepted replay どおり復元しただけで再検証なし）。

higher_joined_tensor_pure1552 R2：原の二因子への明示線型同型 higherJoinedTensor1552 が、真のテンソル積 x⊗(u,y) を二成分の同じxを持つ pure 行へ写す。これで実paired核を通常の純積rosterへ移す型を供給。Strict 2.658秒 / 2,773,412KiB、K 4.109秒 / 2,432,016KiB、標準3公理。R1のDecidableEq不足は診断。

higher_actual_slot_load_eval1552 R2 K：slotPrescriptionPolynomial の評価を、実選択された同一 z を用いた元の λF_owner + base offset の三和へ成分ごとに厳密に戻した。共同スカラー非零を hit で得た場合、joined quotient の C と別の C を用意する必要がない。Strict 3.151秒 / 2,772,320KiB、K 4.230秒 / 2,430,796KiB、標準3公理。

higher_actual_canonical_scalar1552 R4 K：実スカラー基底が固定markを保ち、各普通/追加jを、同じ higherT0PhysicalSlot1331 が選ぶ元spareラベルそのもの（第一成分）に割り当てる。以前の「あるspareが存在」の弱い結論をこの本番allocationで埋める。Strict 6.645秒 / 3,358,076 KiB、K 4.805秒 / 2,948,916 KiB、許容3公理。R1 import復旧不足、R2/R3 Pi.single型推論を分離。追加ガードなし。
