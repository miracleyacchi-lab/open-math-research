# HIGHER 1522: 全spareと元ラベル

全spareの再帰不変量：行表は同じ水平商 W に値を持ち、すべての旧所有者の行写像 F は完全に不変。実 spare i、実 slot j:S(i) ごとに、旧所有者 owner(i,j) と元ベクトル vec(i,j) を保った G_i(vec)=λF_owner(vec) が全既設spareで保たれる。水平row-sumの核は全次数で純積基底を持つ。独立性入力は各元spareの選択荷重から得た元slotベクトルの独立性であり、全空間の別証人ではない。

再帰的な行ラベルは元基底行を Sum.inl で保ち、新spare1本だけを Sum.inr として追加。終端の元ラベルを I⊕Fin n とする明示同型を別モジュールで検査し、元のスカラー higher_zero_scalar_for_join が使うそのラベルのまま、行和の核と純積表示を移す。

残存義務：実際に選択した共同Schubert多項式を固定coreと同じスカラー行上へ引き戻す nonzero 証人、元cap/slot座標からslot familyをこの型へ読戻すこと、ロードした scalar map の hslot および hload を元ラベルで higher_t0_same_quotient_kernel_basis に同時供給すること。原raw GS / 無条件GridSpan / 公式除外なし。別々の開点だけでは合格に数えない。

全spare本体 higher_actual_all_spare_core1522 R4 は厳格2.866秒 / 2,783,272KiB、独立4.098秒 / 2,432,700KiB、許容3公理で合格。R1–R3の停止は依存Finラベルの読み戻し型だけであり数学的失敗ではない。

higher_actual_spare_labels1522 R3 K。I⊕Fin n の元基底行・元spare行をそれぞれ既受理再帰の keep/label に送る厳密な全単射。厳格2.559秒 / 2,771,828KiB、独立3.979秒 / 2,432,660KiB、許容3公理。

higher_actual_spare_row_sum1522 R1 K。実元ラベル I⊕Fin n の行和へ水平核空間の同型を構成し、全純積核基底を移送。元所有者の行写像と各元 spare i の slot/owner 等式をそのまま返す。厳格2.775秒 / 2,779,264KiB、独立3.813秒 / 2,433,564KiB、許容3公理。これでスカラー合流側に使う水平純積核基底を実元ラベルで供給。

higher_actual_spare_load1522 R2 K：元係数 base を spare で0拡張したとき、三つの物理slotへの負荷は各真のspare寄与＋元基底係数和そのもの。従って帰納で維持する実 slot 等式と base 行の同一性から、元の λF_owner+offset の三和が変更されない。厳格2.653秒 / 2,773,040KiB、独立3.752秒 / 2,433,228KiB、標準3公理。次の目的はこの式を anchored scalar polynomial の非零点から読み戻し、同じ physical scalar lift の hload へ直接渡すこと。4モジュール確定、今回これ以上のガードjobなし。
