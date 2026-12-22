# 14:19 継続 — X.2 実H₀復元（担当4）

目的は §8.51 で各候補 receiver の **元の同じ H₀** 上に例外所有者の K 個の自由第三軸を供給すること。今回の枝では、既受理の same_marker_mass_stripe_onto1352、mass_stripe_transverse1352、same_marker_physical_H0_saturation1352、literal_exceptional_saturated_K_set1328、actual_rado_paper_roster1328 を再検証しない。

経路：
1. AttachBase：原 X2SameYOwnerIntersection0245 を無変更で復元。固定 Ui/P 上で任意の onto Y を同じ source frame に持ち上げ、Next/Out を具体的に選んで指定核を実現する。固定 ambient 三面に対する任意の Y の実現を主張しない。
2. Lift：基本ラベル F 上の同一色表を固定例外商 (I→k)/B' に写し、全元ラベル F⊕E の次元予算内で実全射に持ち上げる。原色表を書き換えない。
3. Attach：追加ラベルの Y は自由とし元の全ラベル・傾き・速度・第三座標を保持しつつ、1 と 2 を同じ物理 source frame で合成。
4. FixedB：例外側の元 donor と B' (= 実自由ラベルの像の張る空間) を変えず、Attach と物理 H₀ 飽和を結ぶ。PairH0 は既受理 x2_same_exceptional_frame1207 から例外 donor も構成する版。前者は固定された B' をそのまま使用し、後者では物理自由像の張る空間と測った B' の同一性を商の明示輸送で処理。
5. ExceptionalK：同一 X2RawReceiver0134 上の核飽和から、元の例外 fibre の K 個を直接選ぶ。例外 fibre 全体が K 個とは仮定しない。

なお、局所に終わる場合は公式除外ではない。各行のすべての open を同一原座標環へ戻す witness、guard と hInv で保存される元ラベル、positive/short/long・z=0 の各最終 hRead と hzero は別義務。

## 受理済み（共有 dispatcher）
- Lift: `RectangularH3.X2.mass_stripe_quotient_lift1352`。同じ基底列の指定色を実全射 Y に持ち上げ、同時に色空間から正確な B′ 商への全射 L を与える。Strict 2.617 秒 / 2,411,244 KiB、K 5.195 秒 / 2,082,852 KiB、標準3公理。正確な型・4 SHAは Lift の Lean・accepted。
- V24 p376 の (74) はこの枝では確かに K≤p_i も供給する。今回の Attach はより弱い K≤M_i を P|Ui の全射性からその場で得る。元ラベルは全保持するが、一次 i の余分な Y は固定せず随伴基底とともに選ぶ。この局所飽和証人を (78) 全列独立性の同一点証人と見なさない。
- AttachBase: `RectangularH3.X2.same_actual_Y_and_owner_intersections_0245` の原ソースは warningAsError / subtype 型不一致で不合格。未受理コピーに unused instance の除去、明示合成単射を施した r3 が Strict 3.096秒 / 2,293,180 KiB、K 合格（accepted 参照）、標準3公理。元の受理済みオブジェクトは変更していない。
- Attach: `RectangularH3.X2.attach_same_stripe_source1352`。元の Ui、同じ P、固定された例外商 B′ のもと、同じ色を持つ原ラベル上の物理 Ψ と Next/Out を供給。Strict 3.134秒 / 2,425,636 KiB、K5.158秒 / 2,094,008 KiB、標準3公理。
- FixedB: `RectangularH3.X2.fixed_B_same_marker_H01419`。元の Ui/P、実例外 donor D′・例外 fibre E を固定し、源の W を具体的な差分列のゼロ延長と結び、同じ Ψ・Next/Out で `span (literalCoreColumn …) ⊔ E.sup (freeThirdColumn …).range = ⊤`。任意の固定 Next/Out への延長という主張ではない。Strict3.132秒 / 2,430,144 KiB、標準3公理、独立ログ・ハッシュは FixedB の receipt。
- PairH0: `RectangularH3.X2.same_marker_two_owner_H01352`。同じ P/Ui 上の例外面 J′、実 (77) 核交差、実基本像の次元公式から B′ を選び、その B′ に対し FixedB の一次 Ψ を選ぶ。j の通常・微分と i の実 W を同一 H₀ に入れ、その例外次元飽和を実証。Strict 3.876秒 / 2,441,444 KiB、独立・標準3公理合格（receipt 参照）。
- ExceptionalK: `RectangularH3.X2.same_marker_exceptional_K1352`。元の `X2RawReceiver0134` と `A.core i j`、元の例外 fibre `roster.filter …` の色付けから、`s ⊆ roster`、全 `l∈s` の所有者 j、`s.card = Fintype.card I`、`finrank ((I×J→K) ⧸ span (range (A.core i j))) ≤ literalAugProfile0245 A i j s` を直接供給。strict2.420秒 / 2,423,848 KiB、独立・標準3公理合格（receipt）。実 native guard からこの同一 record を組む段階は未完了。
