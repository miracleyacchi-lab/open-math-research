# 実短枝の最短最終経路（0711）
ここに記す未検証義務は新規受理ではない。ActualRowTableR8 の実row と同一分母 hRead は既受理。ShortActualFullTable draft は ShortCollapseGuard/ShortFullMenuR4 と実全receiver hFull、原(77) next/out/hKill、同一マーク、同一P/Z から d,M,pick を作る直接 consumer。残り helper は原補償・型付きmenu・η特殊化だけ。

## 1. ηを先に固定する
tη = Function.update (0 : Fin 3 → ℂ) 0 η。h0 : eval 0 (d * M.det) ≠0 から tη で同一積非零となる η≠0。R8 の hRead は tη 0≠0 のみを要求し、θ=ρ=0でも成立する。従って eval tη d ≠0、実 L tη の同じ pick の全射性、全ownerの復元傾き単射が同時に成立。旧private restore_oneを別名で無理に消費せず FixedEtaAxis draft の Unit bind 非零評価を使う。複素数上の非零多項式であり有限体上の一般開ではない。

## 2. 同じ原標点で全物理列の多項式族
原 mark equiv e : Fin r ≃ Σu,Site0203 B Q T u を固定する。p u h := e.symm ⟨u,h⟩。y,z は R.donor の原値を読戻し、一切変更しない。ηを固定し、σ_u(h)=R₀.slope(h)+η*shift(u,h)、vel_u(h)=speed_u(h)e_(outA u)+η⁻¹*isExtra(h)e_(outB u)。
x_(u,h)(θ,ρ) = e_u + η θ ρ*(σ_u(h)e_(next u)+θ vel_u(h)).
原 secant (54) に short_physical_secant1702 を適用可能（θ,ρ 非零、σ injective、同じ hCancel と marks）。先に η固定なので全分母は θ,ρ から独立した定数。補正 δ/θ=ηρ により正規化した物理列は θ,ρ に関する多項式族（θ=ρ=0にも定義可能）。各c:
- ordinary: pureCyclic2258 e_(receiver c) y_mark z_mark（第一腕、全パラメータで範囲内、ordinary0134）
- difference: Σ_l w_l pure((vel_l−vel_h)/(σ_l−σ_h),y_l,z_h) + ηρ * Σ_l v_l pure(σ_next(l)e_nextnext + θ vel_next(l),y_next(l),z_h).
- kind=2 は上の全補償列を η 倍。
short_physical_secant1702, short_physical_secant_row1741, short_physical_correction1741 を実消費し、同じ P_g/Z_g の物理row mapを適用した係数が、実 L(η,θ,ρ) と一致。θ=ρ=0では補正消滅。固定ηで unscaled W′の非投影成分の η⁻¹ pole を問題にしない。η=0に全物理列を誤って拡張しない。

## 3. θ=ρ=0のtop strip族（必要条件）
各 g で P_g.ker=span own y、Z_g.ker=span(own z ∪ predecessor z)、P_g/Z_g全射、own/predecessor y span=⊤ が実原点から導かれること。
own y strip と own z strip は原第三・第二腕の x_(g,h)(θ,ρ) を使う。θ=ρ=0 では e_g⊗ y_h⊗ 任意 z と e_g⊗ 任意 y⊗ z_h。
predecessor p には next p=g。各二ラベル l,h について native_secant_col_mem2258 による normalized first factor e_g + θ*(vel_p(l)-vel_p(h))/(σ_p(l)-σ_p(h)) の純積 y_p(l) z_p(h) はθ,ρ≠0で原 tangent に入る。l=h は e_g の第一腕（同じmark）。σ injective なので分母非零。θ=ρ=0では e_g⊗ y_p(l)⊗ z_p(h)。実own/predecessor Y span=⊤ を predecessor_strip_complete2320 で消費し、predecessor Z strip全体を得る。tensor_head_contains_exact_ker2320 により同じP/Zの積mapのkerがtop族のspanに含まれる。これを各gに適用し全receiver direct-sumのkerを得る。
注意：θ,ρ≠0 の tangent に同じ静的 top kernel 全体が入るとは仮定しない。必要なのは全物理族の θ=ρ=0の span。

## 4. 全物理rankをθ,ρで復元
θ=ρ=0で、top族が全projection kerを含み、残余の実 L(tη) の pick が同じprojectionの全像を張る。よって top∪残余族の全 ambient TensorIndex span=⊤（range+ker）。全式は固定ηで θ,ρ の多項式。Contact.generic_surjective でこの全row rank witnessの非零openを得て X θ * X ρ の共通guardを掛ける。actual tangent containmentは nonzero θ,ρ の各列に short_physical_secant1702/native_secant_col_mem2258/first/second/third armを適用。従って通常の tangentMatrix の range=⊤、標準 GridSpanの出口へ。すべて同じ原 e,y,z,P,Z を保持する。
この top族・全row読戻し/復元の Lean は未実装; 中央全枝の hFull, long/near/marked branch も未閉鎖。局所 h0/hReadの完全な定理はR8で受理済みだが全中央領域GridSpanや公式cutを主張しない。
