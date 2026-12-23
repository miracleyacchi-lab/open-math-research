# E: a=4 V24 6.12–24 (13:38継続)
固定: P50、`four_p50_small_grid_direct1302` (b<10)、c15/c17 GridSpan/Valid、§6.11 `FourV24PencilBaseActual1302`。既受理分再検証なし。一行Galeの容量障害は解消扱いせず、有限候補探索・公式singleton cutはなし。

## 実証明経路 A4-06 (V24 pp32–34)
- `PolyImage-r1/FourPolyMatrixImage1338.lean` (`poly_matrix_image_of_simple_root_checks1338`): det M=C α ∏(X−C tᵢ), α≠0, t単射、全根で f(tᵢ)∈im M(tᵢ) なら ∃g, M*g=f。逆向き `poly_matrix_root_checks_of_image1338` も受理。strict 2.509s/2573720KiB audit 1.907s/2536548KiB K 5.888s/2237988KiB。
- `PolyDegree-r2/FourCyclicPolynomialDegree1338.lean` (`cyclic_poly_degree_bound1338`): M=I+β_jX^d_j at i=π j, β≠0, d_j>0, f=M*g 全座標 deg<N (零可) なら g_j≠0→natDegree g_j+d_j<N。行の係数式も受理。strict 2.544s/2572916KiB audit 2.152s/2536596KiB K6.629s/2237956KiB。
- `Intervals-r2/FourIntervalArithmetic1338.lean` (`interval_full_split_arithmetic1338`, `interval_final_split_arithmetic1338`, `interval_shared_col1338`): 実区間[a,a+q*l+v)の幅Nに対して s=0,N=q+1,s'=l-v または v≤s,0<s,N=q+1,s'=s-v または 0<s<v,N=q+2,s'=l-v+s。終区間 k*l は幅≤q または幅q+1,0<s≤v。共有切断列は実ラベル (b−1)/l=b/l。strict4.511s/2625396KiB audit2.305s/2537784KiB K8.030s/2245160KiB。
- `PolyCoeff-r1/FourCyclicCoefficient1338.lean`: `cyclic_poly_coeff_at1338`, `cyclic_poly_coeff_zero_above1338`, `cyclic_poly_coeff_origin1338`, `cyclic_width_q1_top1338`, `cyclic_width_q2_top1338`。実最高係数は q+1 幅で U 定数、q+2幅で U 1次/W 定数。strict3.041s/2568144KiB audit2.051s/2536828KiB K7.118s/2237752KiB。

すべて `RectangularH3.Four.V24` namespace、許容3公理以内。定理完全型は原ソース。親の§6.12 cycle determinant/roots/left核と共有(同じi=π j向き)、再実装しない。

## 未供給
- `Seam`, `IntervalPoly`, `IntervalCarry`, `IntervalChain`: 区間の実係数、前向きsupport/逆zero、同じ原列ラベルのcarry、全k列零。進行中、受理状態は追記する。
- §6.13のv=0/丸ごと区間は幅≤qによる同一degree証明を消費。§6.14–15のモニック補間（印係数抽出、二通常行+D微分行、ε極限）、実同一Pencil rank→gale→GridSpan、§6.17–24 paired枝は残る。
- 今回新規の無条件 GridSpan・Valid・公式cutなし。b≥10のa4全称根は未閉鎖。A4-08の既成3分岐Budget実P50消費およびA4-05差係数式は現時点未起動。

## 13:50追加受理
- `Seam/FourCyclicCarry1338.lean`: `cyclic_width_le_q_zero1338`, `cyclic_q1_carry1338`, `cyclic_q2_carry1338` 全三分岐のforward support/carryとback-substitution。strict3.241s/2585828KiB audit2.159s/2537300KiB K7.955s/2238500KiB。
- `IntervalPoly-r1/FourIntervalCoefficients1338.lean`: `interval_poly_coeff1338`, `interval_poly_degree1338`, `interval_poly_adjacent1338` 元列そのものの係数、degree、共有切断列の前係数=後定数。strict2.399s/2564764KiB audit2.002s/2537880KiB K6.974s/2238844KiB。
- `IntervalCarry/FourIntervalCarryActual1338.lean`: `interval_full_carry_actual1338`, `interval_final_zero_actual1338`、元X₀から実区間width/s/s′/係数を同時消費。完全区間の末係数がzeroなら全体zero、最後の短区間は必ずzero。strict2.740s/2578652KiB audit2.412s/2539108KiB K8.248s/2240596KiB。
- `CycleSpecialization/FourCyclicSchedule1338.lean`: `cyclicShiftPerm1338`, `cyclic_shift_val1338 hv j : (cyclicShiftPerm1338 hv j).val=(j.val+v)%l`, `carryDegrees_sum1338 hv : (∑ j:Fin l,carryDegrees1338 l q v j)=q*l+v`。§6.12原矩陣の実シフトと根の個数。strict2.417s/2565752KiB audit2.098s/2537440KiB K7.152s/2238844KiB。

## 13:52–54追加
- `IntervalChain-r2/FourIntervalChainActual1338.lean` の `interval_chain_actual_zero1338`：m'=q*l+v, 0<q,0<v, v<l, J>0, (J−1)m'<k*l≤Jm'、全i<Jで同じ原X₀の実区間多項式が同じMの像に入るなら全r<k,X₀ r=0。forward supportとbackward zeroを本当に全区間へ帰納。strict3.341s/2588020KiB audit2.222s/2539636KiB K6.819s/2241124KiB。
- `PaperConsumer/FourP50V24Budgets1302.lean` `four_p50_wide_long1302`, `four_p50_v24_budgets1302` 完全合格。実 P50/Strict/10≤b のとき b+4≤c、V24偶数通常・奇数均衡・pairedの三分岐の正確な存在budgetを受理（全型は源）。strict2.439s/2581200KiB audit2.049s/2540652KiB K3.275s/2245124KiB。幾何出口は未供給。
- `ActualInterpolation/FourActualIntervalInterpolation1338.lean` `actual_interval_interpolation1338`：実m'=q*l+v/全J区間に共通の t:Fin m'→ℂ 単射・全点非零、ζ同じ根ラベルの非零covectorsを選ぶ。全実区間のζ·f(t)=0 だけで全X₀列が零。strict2.858s/3237680KiB, audit2.816s/3207288KiB 標準3公理受理、初回K17.013s/206520KiB timeoutでreplaying前停止。K-onlyのLP比較でroot先頭変更は25 object異版のため採用せず。元順序、空の3stageのみ除去でfirst provider維持。初回K-only PATH未設定によりlean未起動0.039秒、数学失敗ではない。K本再生は未受理、別途正規起動の結果を追記。
- `PaperJet/FourV24DifferenceJet1225.lean` は型/パーサ不合格。§6.12実接線差商は未閉鎖。新規公式cutなし。

## 13:54:31確定
正規PATH、単一ロック、床4450000KiB、元順序維持・空3stage削除のK-onlyは17.046s/771124KiB exit124、replaying表示以前。前後 `before.sha256` のsource/olean/strict/audit完全一致。原K17.013s timeoutおよび未起動PATHエラーも別ログ保存。以後同型再走禁止。次回はt/ζのFin(q*l+v)実専門化だけを受理した小さな入力境界→全実区間hImage/chain消費に分け、実際の最小推移importの成否を測定。今回の原全区間実補間はstrict/audit-onlyでK未受理、無条件GridSpanでも公式cutでもない。

今回終点：V24 §6.12実cycle roots/left imageは親受理（PaperCycleFullInterpolation1338）、Eの§6.13実列連鎖・次数合計・P50三分岐budgetは厳格/独立受理。§6.14–15の同一Pencil+二通常/D印行+差商+補間係数/ε極限、§6.17–24 pairedは未供給。丸ごと列割当ては幅≤q消費を使う。a4全称のP50 Wide b≥10 は未閉鎖。既受理b<10、c15/c17不変更。全H3Exact・新規公式cut未完。
