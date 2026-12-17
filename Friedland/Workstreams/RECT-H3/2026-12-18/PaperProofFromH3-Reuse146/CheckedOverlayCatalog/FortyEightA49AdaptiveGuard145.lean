import FortyEightIntegralMeasuredProfile141

/-! The scalar a=49 adaptive-compression argument. The geometric input is
the actual balanced-graph inequality and actual compressed-Hessian
dimension comparisons (not freely sampled contact planes). -/
namespace RectangularH3.FortyEight
open scoped Nat

noncomputable section

private def leaf49Tau145 : ℝ := 333/250
private def leaf49C145 : ℝ := 2071/2000
private def leaf49p145 : ℝ := 19293/20000
private def leaf49Gu145 : ℝ := 10561/10000
private def leaf49Gl145 : ℝ := 527/500

def leaf49Graph145 (x v : ℝ) : Prop :=
  8*x*(1-(1-x)/leaf49Tau145-v)≤v*(1-v)

theorem leaf49_graph_small_y145 {x y v : ℝ}
    (hy1 : y<1) (hv1 : v≤1)
    (hV : v≤1-leaf49p145*(1-y)) (hX : 1-x≤leaf49Gu145*(1-y))
    (hGraph : leaf49Graph145 x v) : y≤719/1000 := by
  have hTA : 0<leaf49Tau145 := by norm_num [leaf49Tau145]
  have hPP : 0≤leaf49p145 := by norm_num [leaf49p145]
  have hGU : 0≤leaf49Gu145 := by norm_num [leaf49Gu145]
  have hCoef : 0<leaf49p145-leaf49Gu145/leaf49Tau145 := by
    norm_num [leaf49p145,leaf49Gu145,leaf49Tau145]
  have hXcap : x≤703/1000 := by
    by_contra! hbad
    let w := 1-leaf49p145*(1-y)
    have hvw : v≤w := hV
    have hw1 : w≤1 := by
      dsimp [w]
      have h := mul_nonneg hPP (sub_nonneg.mpr hy1.le)
      linarith
    have hmon : 0≤(w-v)*(8*x+1-v-w) :=
      mul_nonneg (sub_nonneg.mpr hvw) (by linarith)
    have hF : 8*x*(1-(1-x)/leaf49Tau145-w)≤w*(1-w) := by
      unfold leaf49Graph145 at hGraph
      nlinarith only [hGraph,hmon]
    have hFrac : (1-x)/leaf49Tau145≤(leaf49Gu145/leaf49Tau145)*(1-y) := calc
      _ ≤ (leaf49Gu145*(1-y))/leaf49Tau145 := div_le_div_of_nonneg_right hX hTA.le
      _ = _ := by ring
    have hInner : (leaf49p145-leaf49Gu145/leaf49Tau145)*(1-y)≤
        1-(1-x)/leaf49Tau145-w := by
      unfold w
      nlinarith only [hFrac]
    have hProd := mul_le_mul_of_nonneg_left hInner (show 0≤8*x by positivity)
    have hUpper : w*(1-w)≤leaf49p145*(1-y) := by
      have hw : 1-w=leaf49p145*(1-y) := by unfold w; ring
      rw [hw]
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hw1 (mul_nonneg hPP (sub_nonneg.mpr hy1.le)))
    have hCoeff0 : leaf49p145<8*(703/1000:ℝ)*(leaf49p145-leaf49Gu145/leaf49Tau145) := by
      norm_num [leaf49p145,leaf49Gu145,leaf49Tau145]
    have hCoeff : leaf49p145<8*x*(leaf49p145-leaf49Gu145/leaf49Tau145) :=
      hCoeff0.trans (mul_lt_mul_of_pos_right (by linarith) hCoef)
    have hPos := mul_lt_mul_of_pos_right hCoeff (sub_pos.mpr hy1)
    nlinarith only [hF,hProd,hUpper,hPos]
  have hBound : 1-(703/1000:ℝ)>leaf49Gu145*(1-719/1000) := by norm_num [leaf49Gu145]
  by_contra! hb
  have h1 := mul_le_mul_of_nonneg_left (show 1-y≤1-(719/1000:ℝ) by linarith) hGU
  linarith

theorem leaf49_project_test145 {x y v u Y : ℝ}
    (hy : 0<y) (hyY : y≤Y) (hV : v≤leaf49C145*y)
    (hC : leaf49C145*Y≤1)
    (hu : 0≤u)
    (hzero : leaf49C145<8*u*(1-1/leaf49Tau145))
    (hend : leaf49C145*(1-leaf49C145*Y)<
      8*u*(1-1/leaf49Tau145+(u/leaf49Tau145-leaf49C145)*Y))
    (hGraph : leaf49Graph145 x v) : x<u*y := by
  have hTA : 0<leaf49Tau145 := by norm_num [leaf49Tau145]
  have hCC : 0<leaf49C145 := by norm_num [leaf49C145]
  by_contra! hbad
  let w := leaf49C145*y
  have hw : w≤1 := (mul_le_mul_of_nonneg_left hyY hCC.le).trans hC
  have hvw : v≤w := hV
  have hUC : leaf49C145<8*u := by
    have hft : 1-1/leaf49Tau145≤1 := sub_le_self _ (by positivity)
    exact hzero.trans_le (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hft (show 0≤8*u by positivity)))
  have hX : w≤8*x := by
    have he := mul_le_mul_of_nonneg_right hUC.le hy.le
    nlinarith only [he,hbad]
  have hmon : 0≤(w-v)*(8*x+1-v-w) :=
    mul_nonneg (sub_nonneg.mpr hvw) (by linarith)
  have hF : 8*x*(1-(1-x)/leaf49Tau145-w)≤w*(1-w) := by
    unfold leaf49Graph145 at hGraph
    nlinarith only [hGraph,hmon]
  let D₀ := 8*u*(1-1/leaf49Tau145)-leaf49C145
  let D₁ := 8*u*(u/leaf49Tau145-leaf49C145)+leaf49C145^2
  have h₀ : 0<D₀ := by dsimp [D₀]; linarith
  have h₁ : 0<D₀+D₁*Y := by dsimp [D₀,D₁]; nlinarith only [hend]
  have hAffine : 0<D₀+D₁*y := by
    by_cases hSign : 0≤D₁
    · exact add_pos_of_pos_of_nonneg h₀ (mul_nonneg hSign hy.le)
    · apply h₁.trans_le
      have h := mul_le_mul_of_nonpos_left hyY (le_of_not_ge hSign)
      linarith
  have hReal :
      leaf49C145*(1-leaf49C145*y)<8*u*(1-1/leaf49Tau145+(u/leaf49Tau145-leaf49C145)*y) := by
    dsimp [D₀,D₁] at hAffine
    nlinarith only [hAffine]
  have hcy : 0≤leaf49C145*(1-leaf49C145*y) := mul_nonneg hCC.le
    (sub_nonneg.mpr hw)
  have hBident : 1-(1-u*y)/leaf49Tau145-w =
      1-1/leaf49Tau145+(u/leaf49Tau145-leaf49C145)*y := by
    unfold w
    simp only [div_eq_mul_inv]
    ring
  have hB0 : 0≤1-(1-u*y)/leaf49Tau145-w := by
    have he : 8*u*(1-(1-u*y)/leaf49Tau145-w)>0 := by
      rw [hBident]
      exact hcy.trans_lt hReal
    by_contra! hh
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0≤8*u by positivity) hh.le
    linarith
  have hB1 : 1-(1-u*y)/leaf49Tau145-w≤1-(1-x)/leaf49Tau145-w := by
    have h := div_le_div_of_nonneg_right (show 1-x≤1-u*y by linarith) hTA.le
    linarith
  have hMul : 8*(u*y)*(1-(1-u*y)/leaf49Tau145-w)≤
      8*x*(1-(1-x)/leaf49Tau145-w) :=
    mul_le_mul (by linarith) hB1 hB0 (by nlinarith only [hbad, mul_nonneg hu hy.le])
  have hp := mul_lt_mul_of_pos_right hReal hy
  have hd : w*(1-w)=leaf49C145*(1-leaf49C145*y)*y := by unfold w; ring
  have he : 8*(u*y)*(1-(1-u*y)/leaf49Tau145-w) =
      (8*u*(1-1/leaf49Tau145+(u/leaf49Tau145-leaf49C145)*y))*y := by
    rw [hBident]
    ring
  have hf := hMul.trans hF
  rw [he,hd] at hf
  exact (not_lt_of_ge hf) hp

theorem leaf49_projection_initial145 {x y v : ℝ} (hy : 0<y)
    (hY : y≤719/1000) (hV : v≤leaf49C145*y) (hB : leaf49Graph145 x v) :
    x<(93/100)*leaf49Gl145*y := by
  apply leaf49_project_test145 (u:=(93/100)*leaf49Gl145) (Y:=719/1000) hy hY hV
  · norm_num [leaf49C145]
  · norm_num [leaf49Gl145]
  · norm_num [leaf49Tau145, leaf49C145, leaf49Gl145]
  · norm_num [leaf49Tau145, leaf49C145, leaf49Gl145]
  · exact hB

theorem leaf49_projection_improved145 {x y v : ℝ} (hy : 0<y)
    (hY : y≤3/20) (hV : v≤leaf49C145*y) (hB : leaf49Graph145 x v) :
    x<(7/10)*leaf49Gl145*y := by
  apply leaf49_project_test145 (u:=(7/10)*leaf49Gl145) (Y:=3/20) hy hY hV
  · norm_num [leaf49C145]
  · norm_num [leaf49Gl145]
  · norm_num [leaf49Tau145, leaf49C145, leaf49Gl145]
  · norm_num [leaf49Tau145, leaf49C145, leaf49Gl145]
  · exact hB

private def leaf49G145 (Q : ℝ) : ℝ := (24/25)*Q-1
private def leaf49U145 (Q : ℝ) : ℝ := (26/25)*Q-1+1/leaf49G145 Q

theorem leaf49_adaptive_hessian145 {Q : ℝ} {m : ℕ}
    (hQ : 3≤Q) (hQ' : Q≤4) (hm : 0<m) (hmL : m≤929)
    (hsmall : ∀ t : ℕ, 0<t → t≤m → (t:ℝ)<43*leaf49G145 Q →
      (t:ℝ)*min ((7/100)*(m:ℝ)) t/2≤leaf49U145 Q*m)
    (hfull : m≤122 → (m:ℝ)<43*leaf49G145 Q →
      (633/2500)*(m:ℝ)^2≤leaf49U145 Q*m) :
    m≤14 := by
  let G := leaf49G145 Q
  let U := leaf49U145 Q
  have hg : 47/25≤G := by dsimp [G,leaf49G145]; nlinarith
  have hgU : G≤71/25 := by dsimp [G,leaf49G145]; nlinarith
  have hgP : 0<G := by linarith
  have hu : 1/G≤(25/47:ℝ) := calc
    1/G ≤ 1/(47/25:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hg
    _ = _ := by norm_num
  let t : ℕ := ⌊43*G⌋₊-1
  have hf₁ : 1≤⌊43*G⌋₊ := Nat.le_floor (show ((1:ℕ):ℝ)≤43*G by push_cast; linarith)
  have htcast : (t:ℝ)=(⌊43*G⌋₊:ℕ)-1 := by
    change ((⌊43*G⌋₊-1:ℕ):ℝ)=(⌊43*G⌋₊:ℕ)-1
    rw [Nat.cast_sub hf₁,Nat.cast_one]
  have htLo : 43*G-2<(t:ℝ) := by
    have he := Nat.lt_floor_add_one (43*G)
    rw [htcast]
    linarith
  have htTop : (t:ℝ)<43*G := by
    rw [htcast]
    have he := Nat.floor_le (show 0≤43*G by positivity)
    linarith
  have ht81 : (78:ℝ)<t := by linarith
  have htpos : 0<t := Nat.cast_pos.mp (by linarith : 0<(t:ℝ))
  have htu : (t:ℝ)<123 := by linarith
  have hUn : U≤(26/25)*Q-1+25/47 := by unfold U leaf49U145; linarith
  have hGform : G=(24/25)*Q-1 := rfl
  have hK : U<(7/200)*(t:ℝ) := by nlinarith only [hUn,hGform,hQ,htLo]
  have hmR : (m:ℝ)≤929 := by exact_mod_cast hmL
  have hmpos : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hmt : m<t := by
    by_contra! htm
    have hMin : min ((7/100)*(m:ℝ)) (t:ℝ)=(7/100)*(m:ℝ) := min_eq_left (by linarith)
    have he := hsmall t htpos htm htTop
    rw [hMin] at he
    have hk := mul_lt_mul_of_pos_right hK hmpos
    change _ ≤ U*m at he
    nlinarith only [he,hk]
  have hmR' : (m:ℝ)<t := by exact_mod_cast hmt
  have hm123 : m<123 := by exact_mod_cast (show (m:ℝ)<123 by linarith)
  have hMu : m≤122 := by omega
  have hf := hfull hMu (hmR'.trans htTop)
  have hf' : (633/2500)*(m:ℝ)≤U := by
    apply le_of_mul_le_mul_right _ hmpos
    nlinarith only [hf]
  have hm15 : (m:ℝ)<15 := by nlinarith only [hUn,hQ',hf']
  exact Nat.le_of_lt_succ (by exact_mod_cast hm15)

theorem leaf49_old_submersion_scala145 {b R K e : ℕ}
    (hb : 858≤b) (hR : 45*b≤R+189) (hK : 45≤K) (he₀ : 0<e) (he : e≤43) :
    2*K*(R-e+1)>e*(48*(b-1))+(e-1)*R := by
  have hRe : R-42≤R-e+1 := by omega
  have hL := Nat.mul_le_mul (show 90≤2*K by omega) hRe
  have hU : e*(48*(b-1))+(e-1)*R≤43*(48*(b-1))+42*R :=
    Nat.add_le_add (Nat.mul_le_mul_right _ he) (Nat.mul_le_mul_right _ (by omega))
  have hS : 43*(48*(b-1))+42*R<90*(R-42) := by omega
  exact (hU.trans_lt hS).trans_le hL

/-- The published old-pair inequality at e=44 fails on one physically
admissible strict negative-layer format. This is not a tensor defect. -/
theorem leaf49_live_44_countergate145 :
    Strict 49 858 9641 ∧ L 49 858<9641 ∧
    deficit 49 858 9641=3607 ∧ deficit 49 858 9641<4*(L 49 858-3) ∧
    expected 49 858 9641-1=38434 ∧
    2*45*(38434-44+1) < 44*(48*(858-1))+(44-1)*38434 ∧
    43*(48*(858-1))+(43-1)*38434 < 2*45*(38434-43+1) := by
  constructor
  · exact ⟨by decide,by decide,by decide,by decide⟩
  · decide +kernel

private theorem leaf49_project_to_rank145 {g x y lam R : ℝ}
    (hy : 0<y) (hg : leaf49Gl145≤g) (hlam : lam≤1)
    (hA : (1-R)*g*y≤x) (hx : x<(1-lam)*leaf49Gl145*y) :
    lam<R := by
  by_contra! hr
  have hgl : 0≤leaf49Gl145 := by norm_num [leaf49Gl145]
  have h1 : (1-lam)*leaf49Gl145≤(1-R)*g :=
    mul_le_mul (by linarith) hg hgl (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 hy.le
  linarith

/-- One input boundary for the actual geometric argument: same-mark
flag/graph conditions and the §4 compressed and full product estimates.
It does not identify an arbitrary rank profile with the actual one. -/
theorem leaf49_analytic_guard145 {Q ell x v g r₁ r₂ : ℝ} {m : ℕ}
    (hQ : 3≤Q) (hQ' : Q≤4) (hell : 905≤ell) (hell' : ell≤929)
    (hm : 0<m) (hmEll : (m:ℝ)<ell) (hv : v≤1)
    (hg : leaf49Gl145≤g) (hr₂ : 47/50≤r₂)
    (hX : 1-x≤leaf49Gu145*(1-(m:ℝ)/ell))
    (hV₁ : v≤1-leaf49p145*(1-(m:ℝ)/ell))
    (hV₂ : v≤leaf49C145*((m:ℝ)/ell))
    (hA : (1-r₁)*g*((m:ℝ)/ell)≤x) (hB : leaf49Graph145 x v)
    (hsmall : ∀ t : ℕ, 0<t → t≤m → (t:ℝ)<43*leaf49G145 Q →
      (t:ℝ)*min (min (1/2) (min r₁ r₂)*(m:ℝ)) t/2≤leaf49U145 Q*m)
    (hfull : 3/10≤r₁ → 47/50≤r₂ → (m:ℝ)<43*leaf49G145 Q →
      (633/2500)*(m:ℝ)^2≤leaf49U145 Q*m) :
    m≤14 := by
  have hL : 0<ell := by linarith
  have hy : 0<(m:ℝ)/ell := div_pos (Nat.cast_pos.mpr hm) hL
  have hy1 : (m:ℝ)/ell<1 := (div_lt_one hL).mpr hmEll
  have hY := leaf49_graph_small_y145 hy1 hv hV₁ hX hB
  have hp₁ := leaf49_projection_initial145 hy hY hV₂ hB
  have hr₁ : 7/100<r₁ := leaf49_project_to_rank145 hy hg (by norm_num) hA
    (by simpa only [show (1-(7/100:ℝ))=93/100 by norm_num] using hp₁)
  have hm929 : m≤929 := by
    exact_mod_cast (show (m:ℝ)≤929 by linarith)
  apply leaf49_adaptive_hessian145 hQ hQ' hm hm929
  · intro t ht htm htG
    have hlower : (7/100:ℝ)≤min (1/2) (min r₁ r₂) :=
      le_min (by norm_num) (le_min hr₁.le (by linarith))
    have hh := min_le_min (mul_le_mul_of_nonneg_right hlower (Nat.cast_nonneg m))
      (le_rfl : (t:ℝ)≤t)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg t)) (by norm_num)).trans
      (hsmall t ht htm htG)
  · intro hm122 htG
    have hmR : (m:ℝ)≤122 := by exact_mod_cast hm122
    have hY' : (m:ℝ)/ell≤3/20 := (div_le_iff₀ hL).mpr (by linarith)
    have hp := leaf49_projection_improved145 hy hY' hV₂ hB
    have hp' : 3/10<r₁ := leaf49_project_to_rank145 hy hg (by norm_num) hA
      (by simpa only [show (1-(3/10:ℝ))=7/10 by norm_num] using hp)
    exact hfull hp'.le hr₂ htG

#print axioms leaf49_analytic_guard145

/-- Physical floor/ceiling and exact width bounds for the chosen raw
cell. This does not require a specialisation of the tensor marks. -/
theorem leaf49_physical_domain145 {b c : ℕ} (h : Strict 49 b c)
    (hb : 858≤b) (hb' : b≤882) (hs : deficit 49 b c/L 49 b=3) :
    let ell := L 49 b
    let E := deficit 49 b c
    let R := expected 49 b c-1
    905≤ell ∧ ell≤929 ∧ 3*ell≤E ∧ E<4*ell ∧
    45*b≤R+189 ∧ E≤5*(b-1) ∧ 41*(b:ℝ)/4-94<(c:ℝ)-(ell:ℝ) ∧
    (ell:ℝ)/((c:ℝ)-(ell:ℝ))≤21/200 ∧
    leaf49Gl145≤(ell:ℝ)/((b:ℝ)-1) ∧ (ell:ℝ)/((b:ℝ)-1)≤leaf49Gu145 := by
  let ell := L 49 b
  let E := deficit 49 b c
  let r := expected 49 b c
  let R := r-1
  have hL : ell=b+47 := by unfold ell L; omega
  have hL' : 0<ell := by omega
  have hE1 : r+E=49*b := by
    have hroom := Mixed.strict_radial_room132 h
    change expected 49 b c+(49*b-expected 49 b c)=49*b
    omega
  have hs' : E/ell=3 := hs
  have hmod := Nat.mod_lt E hL'
  have hmodD := Nat.mod_add_div E ell
  rw [hs',Nat.mul_comm ell 3] at hmodD
  have hElo : 3*ell≤E := by omega
  have hEup : E<4*ell := by omega
  have hRL : 45*b≤R+189 := by dsimp [R]; omega
  have hEB : E≤5*(b-1) := by omega
  have hden : 0<ell+c := by omega
  have hDef : r=(49*b*c) ⌈/⌉ (ell+c) := by
    unfold r expected
    rw [show 49+b+c-2=ell+c by omega]
  have hRlt : (ell+c)*(r-1)<49*b*c := by
    by_contra! hs'
    have hr := (ceilDiv_le_iff_le_mul hden).mpr hs'
    rw [←hDef] at hr
    have hp : 0<r := by omega
    omega
  have hsum : (ell+c)*r+(ell+c)*E=49*b*ell+49*b*c := by rw [←Nat.mul_add,hE1]; ring
  have hsump : (ell+c)*(r-1)+(ell+c)=(ell+c)*r := by
    rw [←Nat.mul_succ,show (r-1).succ=r by omega]
  have hf : 49*b*ell < (E+1)*(ell+c) := by
    rw [Nat.mul_comm (E+1) (ell+c),Nat.mul_add,Nat.mul_one]
    omega
  have hE1up : E+1≤4*ell := by omega
  have hf' : 49*b*ell < ell*(4*(ell+c)) := by
    calc
      _ < (E+1)*(ell+c) := hf
      _ ≤ (4*ell)*(ell+c) := Nat.mul_le_mul_right _ hE1up
      _ = _ := by ring
  have hcN : 49*b<4*(ell+c) := by
    rw [Nat.mul_comm ell (4*(ell+c))] at hf'
    exact Nat.lt_of_mul_lt_mul_right hf'
  have hbR : (858:ℝ)≤b := by exact_mod_cast hb
  have hbR' : (b:ℝ)≤882 := by exact_mod_cast hb'
  have hLR : (ell:ℝ)=(b:ℝ)+47 := by exact_mod_cast hL
  have hcR : (49:ℝ)*b<4*((ell:ℝ)+c) := by exact_mod_cast hcN
  have hGap : 41*(b:ℝ)/4-94<(c:ℝ)-(ell:ℝ) := by linarith
  have hGap0 : 0<(c:ℝ)-(ell:ℝ) := by linarith
  have hEta : (ell:ℝ)/((c:ℝ)-(ell:ℝ))≤21/200 := by
    apply (div_le_iff₀ hGap0).mpr
    linarith
  have hbPos : 0<(b:ℝ)-1 := by linarith
  have hgamL : leaf49Gl145≤(ell:ℝ)/((b:ℝ)-1) := by
    apply (le_div_iff₀ hbPos).mpr
    unfold leaf49Gl145
    linarith
  have hgamU : (ell:ℝ)/((b:ℝ)-1)≤leaf49Gu145 := by
    apply (div_le_iff₀ hbPos).mpr
    unfold leaf49Gu145
    linarith
  exact ⟨by omega,by omega,hElo,hEup,hRL,hEB,hGap,hEta,hgamL,hgamU⟩

theorem leaf49_old_rank_min145 {b R K : ℕ} (hb : 858≤b)
    (hR : 45*b≤R+189) (hK : R<K*(48+(b-1)-K)) : 45≤K := by
  by_contra! hk
  have hkR : (K:ℝ)≤44 := by exact_mod_cast (show K≤44 by omega)
  have hbs : 1≤b := by omega
  have hdom : K≤48+(b-1) := by omega
  have hKr0 : (R:ℝ)<(K:ℝ)*((48+(b-1)-K:ℕ):ℝ) := by exact_mod_cast hK
  rw [Nat.cast_sub hdom,Nat.cast_add,Nat.cast_sub hbs] at hKr0
  have hKr : (R:ℝ)<(K:ℝ)*(48+((b:ℝ)-1)-K) := by exact_mod_cast hKr0
  have hbR : (858:ℝ)≤b := by exact_mod_cast hb
  have hRR : (45:ℝ)*b≤(R:ℝ)+189 := by exact_mod_cast hR
  have hp : 0≤(44-(K:ℝ))*((b:ℝ)+3-K) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hKr,hRR,hp,hbR]

#print axioms leaf49_physical_domain145
#print axioms leaf49_old_rank_min145

/-- Constants feeding the actual graph premises are justified on the
raw cell from the EXACT_CONTACT_FLAG numerical inequalities. -/
theorem leaf49_flag_constants145 {Q ell B eta K : ℝ}
    (hQ : 3≤Q) (hL : 905≤ell) (hB : 857≤B)
    (he : 0≤eta) (he' : eta≤21/200) (hk : 2≤K) (hk' : K≤5) :
    1+eta*(1/Q+(1-1/Q)*(K-2)/B)≤leaf49C145 ∧
    leaf49p145≤(1-eta/Q)/(1+eta*(K-2)/ell) := by
  have hqP : 0<Q := by linarith
  have hLP : 0<ell := by linarith
  have hBP : 0<B := by linarith
  have hq : 1/Q≤(1/3:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ
  have heq : eta/Q≤(7/200:ℝ) := calc
    _ ≤ (21/200)/Q := div_le_div_of_nonneg_right he' hqP.le
    _ ≤ (21/200)/(3:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ
    _ = _ := by norm_num
  have hkB : (K-2)/B≤(3/857:ℝ) := calc
    _ ≤ 3/B := div_le_div_of_nonneg_right (by linarith) hBP.le
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB
  have hpart : (1-1/Q)*(K-2)/B≤(3/857:ℝ) := calc
    _ ≤ 1*(K-2)/B := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)) hBP.le
    _ ≤ _ := by simpa only [one_mul] using hkB
  have hs : 1/Q+(1-1/Q)*(K-2)/B≤(1/3:ℝ)+3/857 := add_le_add hq hpart
  have htop : 1+eta*(1/Q+(1-1/Q)*(K-2)/B)≤1+(21/200)*((1/3:ℝ)+3/857) :=
    add_le_add_right ((mul_le_mul_of_nonneg_left hs he).trans
      (mul_le_mul_of_nonneg_right he' (by norm_num))) 1
  have hkL : eta*(K-2)/ell≤(21/200)*3/905 := calc
    _ ≤ ((21/200:ℝ)*3)/ell := div_le_div_of_nonneg_right
      (mul_le_mul he' (by linarith) (by linarith) (by norm_num)) hLP.le
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hDen : 0<1+eta*(K-2)/ell := by positivity
  refine ⟨htop.trans (by norm_num [leaf49C145]),?_⟩
  calc
    leaf49p145 ≤ (193/200:ℝ)/(1+(21/200)*3/905) := by norm_num [leaf49p145]
    _ ≤ (193/200:ℝ)/(1+eta*(K-2)/ell) :=
      div_le_div_of_nonneg_left (by norm_num) hDen (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hDen.le

theorem leaf49_fractional_second145 {ell C : ℝ}
    (hL : 905≤ell) (hC : C≤leaf49C145) :
    (47/50:ℝ)≤1-C/((47/49)*(ell/48)) := by
  have hden : 0<(47/49:ℝ)*(ell/48) := by positivity
  have h := (show leaf49C145≤(3/50:ℝ)*(47/49)*(905/48) by norm_num [leaf49C145])
  have h' : C≤(3/50:ℝ)*((47/49)*(ell/48)) := by linarith
  have h'' : C/((47/49)*(ell/48))≤3/50 := (div_le_iff₀ hden).mpr h'
  linarith

#print axioms leaf49_flag_constants145
#print axioms leaf49_fractional_second145

#print axioms leaf49_live_44_countergate145

#print axioms leaf49_graph_small_y145
#print axioms leaf49_projection_initial145
#print axioms leaf49_projection_improved145
#print axioms leaf49_adaptive_hessian145
#print axioms leaf49_old_submersion_scala145
end
end RectangularH3.FortyEight
