import Target
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! SmallWide, exclusively the b≥600 lower side and 3b/4 seam. -/
namespace RectangularH3.SmallWide
open scoped Nat
noncomputable section

private theorem critical_ceiling_bounds148 {a b c : ℕ} (h : Strict a b c) :
    a*b*c ≤ expected a b c*(L a b+c) ∧
      expected a b c*(L a b+c) < a*b*c+(L a b+c) := by
  have ha := h.first
  have hab := h.ordered₁
  have hbc := h.ordered₂
  have hD : a+b+c-2=L a b+c := by unfold L; omega
  have hP : 0<L a b+c := by omega
  let r := expected a b c
  have he : r=(a*b*c)⌈/⌉(L a b+c) := by unfold r expected; rw [hD]
  have hu : a*b*c≤(L a b+c)*r := (ceilDiv_le_iff_le_mul hP).mp he.ge
  have hrP : 0<r := by
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    have hc' : 0<c := by omega
    have hprod := Nat.mul_pos (Nat.mul_pos ha' hb') hc'
    by_contra! hR
    have hrZ : r=0 := by omega
    rw [hrZ,Nat.mul_zero] at hu
    omega
  have hL : (L a b+c)*(r-1)<a*b*c := by
    by_contra! h'
    have hk := (ceilDiv_le_iff_le_mul hP).mpr h'
    rw [←he] at hk
    omega
  have hAdd : (L a b+c)*(r-1)+(L a b+c)=(L a b+c)*r := by
    rw [←Nat.mul_succ,show (r-1).succ=r by omega]
  change a*b*c≤r*(L a b+c) ∧ r*(L a b+c)<a*b*c+(L a b+c)
  rw [Nat.mul_comm r]
  exact ⟨hu,by omega⟩

/-- Exact critical and owner rounding, without any branch-13 input. -/
theorem seam_owner_round148 {a b c : ℕ} (h : Strict a b c) (hLong : L a b≤c) :
    let l := (L a b:ℝ)
    let t := (c:ℝ)-l
    let R := expected a b c
    let m := (R/a:ℕ)
    let D := 2*(m:ℝ)-b
    let Δ := 3*((b:ℝ)-(R:ℝ)/(a:ℝ))-b
    (b:ℝ)*t/(2*l+t)-2<D ∧ D<(b:ℝ)*t/(2*l+t)+2/(a:ℝ) ∧
      (b:ℝ)*(l-t)/(2*l+t)-3/(a:ℝ)<Δ ∧ Δ≤(b:ℝ)*(l-t)/(2*l+t) := by
  let l := (L a b:ℝ)
  let t := (c:ℝ)-l
  let R := expected a b c
  let m := R/a
  let D := 2*(m:ℝ)-(b:ℝ)
  let Δ := 3*((b:ℝ)-(R:ℝ)/(a:ℝ))-(b:ℝ)
  have ha' : 0<a := by have := h.first; omega
  have ha : 0<(a:ℝ) := Nat.cast_pos.mpr ha'
  have hlN : 0<L a b := by have := h.first; unfold L; omega
  have hl : 0<l := Nat.cast_pos.mpr hlN
  have ht : 0≤t := sub_nonneg.mpr (Nat.cast_le.mpr hLong)
  have hP : 0<2*l+t := by linarith
  obtain ⟨hRc,hRc'⟩ := critical_ceiling_bounds148 h
  have hRcR : (a:ℝ)*(b:ℝ)*c≤(R:ℝ)*(l+c) := by dsimp [R,l]; exact_mod_cast hRc
  have hRcR' : (R:ℝ)*(l+c)<(a:ℝ)*(b:ℝ)*c+(l+c) := by dsimp [R,l]; exact_mod_cast hRc'
  let eps := (R:ℝ)/(a:ℝ)-(b:ℝ)*(l+t)/(2*l+t)
  have hRew : 2*l+t=l+c := by dsimp [t]; ring
  have hce : l+t=(c:ℝ) := by dsimp [t]; ring
  have he0 : 0≤eps := by
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hP ha).mpr
    rw [hRew,hce]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hRcR
  have he1 : eps<1/(a:ℝ) := by
    have hQ : (R:ℝ)-1 < ((a:ℝ)*(b:ℝ)*(l+t))/(2*l+t) := by
      apply (lt_div_iff₀ hP).mpr
      rw [hRew,hce]
      nlinarith only [hRcR']
    unfold eps
    apply (sub_lt_iff_lt_add).mpr
    apply (div_lt_iff₀ ha).mpr
    have heq : (1/(a:ℝ) + (b:ℝ)*(l+t)/(2*l+t))*(a:ℝ) =
        1+(a:ℝ)*(b:ℝ)*(l+t)/(2*l+t) := by field_simp
    rw [heq]
    linarith
  let z := ((R%a:ℕ):ℝ)/(a:ℝ)
  have hz₀ : 0≤z := by positivity
  have hz₁ : z<1 := (div_lt_one ha).mpr (Nat.cast_lt.mpr (Nat.mod_lt R ha'))
  have hm₂ : (R:ℝ)/(a:ℝ)=(m:ℝ)+z := by
    apply (div_eq_iff ha.ne').mpr
    unfold z
    rw [add_mul,div_mul_cancel₀ _ ha.ne',mul_comm (m:ℝ) (a:ℝ)]
    exact_mod_cast (Nat.div_add_mod R a).symm
  have hD : D=(b:ℝ)*t/(2*l+t)+2*(eps-z) := by
    unfold D eps
    rw [hm₂]
    field_simp
    ring
  have hΔ : Δ=(b:ℝ)*(l-t)/(2*l+t)-3*eps := by
    unfold Δ eps
    field_simp
    ring
  change (b:ℝ)*t/(2*l+t)-2<D ∧ D<(b:ℝ)*t/(2*l+t)+2/(a:ℝ) ∧
    (b:ℝ)*(l-t)/(2*l+t)-3/(a:ℝ)<Δ ∧ Δ≤(b:ℝ)*(l-t)/(2*l+t)
  rw [hD,hΔ]
  simp only [div_eq_mul_inv] at he1 ⊢
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The low-edge/seam endpoint is a literal integer partition; on the
whole unbounded lower side the antecedent E>3b follows from the ceiling. -/
theorem lower_wide_seam_partition148 {a b c : ℕ}
    (h : Strict a b c) (ha : 13≤a) (hb : 600≤b)
    (_hL : L a b+5≤c) (hU : c+6≤2*L a b) :
    3*b<deficit a b c ∧
      ((4*(c-L a b)≤3*b) ∨ (3*b<4*(c-L a b))) := by
  obtain ⟨_,hceil⟩ := critical_ceiling_bounds148 h
  have hD : 0<L a b+c := by omega
  have hrel : 3*c<2*(L a b+c) := by omega
  have hp : 0<a*b := Nat.mul_pos (by omega) (by omega)
  have hin : 3*(a*b*c)<(2*(a*b))*(L a b+c) := by
    calc
      _ = (a*b)*(3*c) := by ring
      _ < (a*b)*(2*(L a b+c)) := Nat.mul_lt_mul_of_pos_left hrel hp
      _ = _ := by ring
  have hMul : (3*expected a b c)*(L a b+c)<(2*(a*b)+3)*(L a b+c) := by
    calc
      _ = 3*(expected a b c*(L a b+c)) := by ring
      _ < 3*(a*b*c+(L a b+c)) := Nat.mul_lt_mul_of_pos_left hceil (by decide)
      _ = 3*(a*b*c)+3*(L a b+c) := by ring
      _ < (2*(a*b))*(L a b+c)+3*(L a b+c) := Nat.add_lt_add_right hin _
      _ = _ := by ring
  have hr : 3*expected a b c<2*(a*b)+3 := Nat.lt_of_mul_lt_mul_right hMul
  have hA : 13*b≤a*b := Nat.mul_le_mul_right _ ha
  constructor
  · unfold deficit
    omega
  · exact le_or_gt _ _

/-- Raw numerical margins of SEAM_9_24, narrowed to first axes 13..24.
D is a real lift of the balanced owner index, Δ=3E/a−b. -/
theorem upper_seam_common_margins148 {a b t m D Δ : ℝ}
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (ht : 3*b≤4*t)
    (ht' : t≤a+b-8) (hD : D=2*m-b)
    (hlo : b*t/(2*(a+b-2)+t)-2<D) (hhi : D<b*t/(2*(a+b-2)+t)+2/a)
    (hdlo : b*((a+b-2)-t)/(2*(a+b-2)+t)-3/a<Δ)
    (hdhi : Δ≤b*((a+b-2)-t)/(2*(a+b-2)+t)) :
    (262/1000)*b<D ∧ 378≤m ∧ D<b/3+2/a ∧
    3/2<Δ ∧ Δ<(105/1000)*b ∧
    (t≤(17/20)*b→D≤(461/1000)*m) ∧
    ((17/20)*b<t→(287/1000)*b<D) := by
  let l := a+b-2
  let s := 2*l+t
  have haP : 0<a := by linarith
  have hbP : 0<b := by linarith
  have hL : b≤l := by dsimp [l]; linarith
  have hLu : l≤b+22 := by dsimp [l]; linarith
  have hP : 0<s := by dsimp [s]; linarith
  have ht0 : 0<t := by linarith
  have htL : t≤l-6 := by dsimp [l]; linarith
  have hd0 : (2655/10000:ℝ)≤t/s := by apply (le_div_iff₀ hP).mpr; dsimp [s]; linarith
  have hd0b : (2655/10000)*b≤b*t/s := calc
    _ = b*(2655/10000) := by ring
    _ ≤ b*(t/s) := mul_le_mul_of_nonneg_left hd0 hbP.le
    _ = _ := (mul_div_assoc _ _ _).symm
  have hDlow : (262/1000)*b<D := by change b*t/s-2<D at hlo; linarith
  have hM : 378≤m := by linarith
  have hd3 : t/s<1/3 := by apply (div_lt_iff₀ hP).mpr; dsimp [s]; linarith
  have hDb : b*t/s<b/3 := calc
    _ = b*(t/s) := mul_div_assoc _ _ _
    _ < b*(1/3) := mul_lt_mul_of_pos_left hd3 hbP
    _ = _ := by ring
  have hDup : D<b/3+2/a := calc
    D < b*t/s+2/a := hhi
    _ < _ := by linarith only [hDb]
  have hsmax : s≤(31/10)*b := by dsimp [s]; linarith
  have hDlow1 : (60/31:ℝ)≤b*(l-t)/s := by
    apply (le_div_iff₀ hP).mpr
    have hp1 := mul_le_mul_of_nonneg_left (show 6≤l-t by linarith) hbP.le
    linarith
  have h3 : 3/a≤(3/13:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hΔlo : 3/2<Δ := calc
    (3/2:ℝ) < b*(l-t)/s-3/a := by linarith
    _ < Δ := hdlo
  have hDeltaDiv : (l-t)/s<(105/1000:ℝ) := by
    apply (div_lt_iff₀ hP).mpr
    dsimp [s]
    linarith
  have hΔhi : Δ<(105/1000)*b := calc
    Δ ≤ b*(l-t)/s := hdhi
    _ = b*((l-t)/s) := mul_div_assoc _ _ _
    _ < b*(105/1000) := mul_lt_mul_of_pos_left hDeltaDiv hbP
    _ = _ := by ring
  refine ⟨hDlow,hM,hDup,hΔlo,hΔhi,?_,?_⟩
  · intro hshort
    have hsmall : t/s≤(17/57:ℝ) := by apply (div_le_iff₀ hP).mpr; dsimp [s]; linarith
    have hsB : b*t/s≤(17/57)*b := calc
      _ = b*(t/s) := mul_div_assoc _ _ _
      _ ≤ b*(17/57) := mul_le_mul_of_nonneg_left hsmall hbP.le
      _ = _ := by ring
    have haInv : 2/a≤(2/13:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
    change D<b*t/s+2/a at hhi
    have hD299 : D≤(299/1000)*b := by linarith only [hhi,hsB,haInv,hb]
    linarith
  · intro hlong
    have hlarge : (2905/10000:ℝ)≤t/s := by apply (le_div_iff₀ hP).mpr; dsimp [s]; linarith
    have hBlarge : (2905/10000)*b≤b*t/s := calc
      _ = b*(2905/10000) := by ring
      _ ≤ b*(t/s) := mul_le_mul_of_nonneg_left hlarge hbP.le
      _ = _ := (mul_div_assoc _ _ _).symm
    change b*t/s-2<D at hlo
    linarith

/-- The plain seam projected-slot bounds on the incoming regular size,
without requiring the geometric core to span. -/
theorem upper_seam_projected_width148 {b m D p K : ℝ}
    (hb : 600≤b) (hD : D=2*m-b) (hDc : (262/1000)*b<D)
    (hM : 378≤m) (hp : m-13≤p) (hK : K≤b-m) :
    K+5≤p ∧ (D≤(461/1000)*m→2*(D+2)≤p) := by
  exact ⟨by linarith only [hb,hD,hDc,hp,hK],fun h => by linarith only [hM,h,hp]⟩

/-- Exact late-seam residue avoidance fits in the actual integer D
choices, even at the limiting width 600. The interval reserve is a
scalar conclusion, not a rank or incidence conclusion. -/
theorem upper_seam_residue_margin148 {b D S : ℝ} (hb : 600≤b)
    (hD : (287/1000)*b<D)
    (hS : S≤24*((((23/48:ℝ)*(3061/1000)+4/600)/(287/1000))+2)) :
    S<172 ∧ S<D := by
  have hNum : (24:ℝ)*((((23/48:ℝ)*(3061/1000)+4/600)/(287/1000))+2)<172 := by norm_num
  have hD172 : 172<D := by linarith
  exact ⟨hS.trans_lt hNum,(hS.trans_lt hNum).trans hD172⟩

/-- Integral improvement D≤⌊b/3⌋ used at both seam endpoints. -/
theorem upper_seam_D_integral148 {b D : ℕ} {a : ℝ} (ha : 13≤a)
    (hD : (D:ℝ)<(b:ℝ)/3+2/a) : 3*D≤b := by
  have he : (2:ℝ)/a≤2/13 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hm : (3:ℝ)*(D:ℝ)<(b:ℝ)+1 := by linarith
  have hn : 3*D<b+1 := by exact_mod_cast hm
  omega

/-- The non-adjacent three-width gate really uses two independent
mechanical-word controls: the length-two and length-four discrepancies.
No periodic samples of b are involved. -/
theorem upper_seam_nonadjacent_bits148 {s : ℤ} {α : ℝ} {u₀ u₁ u₂ u₃ : ℕ}
    (hα : α<1) (hΔ : (3:ℝ)*α-s>3/2)
    (hu₂ : u₂≤1)
    (hpair : 2*α-1<(u₀:ℝ)+u₁)
    (hquad : 4*α-1<(u₀:ℝ)+u₁+u₂+u₃) :
    s+1≤(u₀:ℤ)+u₁+u₃ := by
  have hsR : (s:ℝ)<2 := by linarith
  have hsN : s<2 := by exact_mod_cast hsR
  by_cases hz : s≤-1
  · omega
  have hcases : s=0 ∨ s=1 := by omega
  rcases hcases with rfl | rfl
  · have hp : (0:ℝ)<(u₀:ℝ)+u₁ := by push_cast at hΔ; linarith
    have hpN : 0<u₀+u₁ := by exact_mod_cast hp
    omega
  · have hq : (2:ℝ)<(u₀:ℝ)+u₁+u₂+u₃ := by push_cast at hΔ; linarith
    have hqN : 2<u₀+u₁+u₂+u₃ := by exact_mod_cast hq
    omega

/-- For the lower unbounded-width proof's small-D profile branch,
t≤18 is exact. Past width 13361 these profiles are already inside
the earlier four-owner width test, without needing the bounded list. -/
theorem small_D_wide_tail148 {a b t : ℕ} (ha : a≤24) (hb : 600≤b)
    (hAt : (b:ℝ)*(t:ℝ)/(2*((a:ℝ)+b-2)+t)<9) :
    t≤18 ∧ (13362≤b → (a*t-1)*(2*a-4+t)<2*b ∧ 3*t+8≤b) := by
  have hbR : (600:ℝ)≤b := Nat.cast_le.mpr hb
  have haR : (a:ℝ)≤24 := Nat.cast_le.mpr ha
  have htR : 0≤(t:ℝ) := Nat.cast_nonneg _
  have ha0 : 0≤(a:ℝ) := Nat.cast_nonneg _
  have hDen : 0<2*((a:ℝ)+b-2)+t := by linarith
  have hmul := (div_lt_iff₀ hDen).mp hAt
  have ht : (t:ℝ)<19 := by
    by_contra! h19
    have hf := mul_le_mul_of_nonneg_left h19 (show 0≤(b:ℝ)-9 by linarith)
    nlinarith only [hmul,hf,hbR,haR]
  have htn : t<19 := by exact_mod_cast ht
  refine ⟨by omega,fun hb' => ⟨?_,by omega⟩⟩
  have hL : a*t-1≤431 := by
    have hh := Nat.mul_le_mul ha (show t≤18 by omega)
    omega
  have hR : 2*a-4+t≤62 := by omega
  have h := Nat.mul_le_mul hL hR
  omega

/-- Exact actual-format entrance to the projected upper-seam gates
of row #4, at its assigned 3b/4 boundary. -/
theorem upper_smallwide_actual148 {a b c : ℕ}
    (h : Strict a b c) (ha : 13≤a) (ha' : a≤24) (hb : 600≤b)
    (hL : L a b+5≤c) (hU : c+6≤2*L a b)
    (ht : 3*b≤4*(c-L a b)) :
    let t := (c:ℝ)-(L a b:ℝ)
    let R := expected a b c
    let m := (R/a:ℕ)
    let D := 2*(m:ℝ)-b
    let Δ := 3*((b:ℝ)-(R:ℝ)/(a:ℝ))-b
    3*b<deficit a b c ∧ (262/1000)*b<D ∧ 378≤m ∧
    3/2<Δ ∧ Δ<(105/1000)*b ∧
    (t≤(17/20)*b→D≤(461/1000)*m) ∧
    ((17/20)*b<t→(287/1000)*b<D) := by
  have hLC : (L a b:ℝ)=(a:ℝ)+(b:ℝ)-2 := by
    unfold L
    have h₂ : 2≤a+b := by omega
    rw [Nat.cast_sub h₂,Nat.cast_add,Nat.cast_ofNat]
  let t := (c:ℝ)-(L a b:ℝ)
  have hLc : L a b≤c := by omega
  have htR : (3:ℝ)*b≤4*t := by
    unfold t
    rw [←Nat.cast_sub hLc]
    exact_mod_cast ht
  have hUC : (c:ℝ)+6≤2*(L a b:ℝ) := by exact_mod_cast hU
  have hUR : t≤(a:ℝ)+(b:ℝ)-8 := by unfold t; linarith
  obtain ⟨hlo,hhi,hdlo,hdhi⟩ := seam_owner_round148 h hLc
  have hTL : (c:ℝ)-((a:ℝ)+(b:ℝ)-2)=t := by unfold t; rw [hLC]
  rw [hLC,hTL] at hlo hhi hdlo hdhi
  obtain ⟨hDl,hM,_,hΔl,hΔu,hEarly,hLate⟩ :=
    upper_seam_common_margins148 (a := (a:ℝ)) (b := (b:ℝ)) (t := t)
      (by exact_mod_cast ha) (by exact_mod_cast ha')
      (by exact_mod_cast hb) htR hUR rfl hlo hhi hdlo hdhi
  exact ⟨(lower_wide_seam_partition148 h ha hb hL hU).1,hDl,(by exact_mod_cast hM),hΔl,hΔu,hEarly,hLate⟩

/-- The three published repeated-region margins below 3b/4. This is
separate from the small-D polynomial/packet branch and from the late
SEAM_9_24 residue allocation. -/
theorem lower_wide_repeated_margins148 {a b t m D : ℝ}
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b)
    (ht : (43/100)*b≤t) (ht' : t≤(3/4)*b)
    (hD : D=2*m-b)
    (hlo : b*t/(2*(a+b-2)+t)-2<D) (hhi : D<b*t/(2*(a+b-2)+t)+2/a) :
    101<D ∧ 350<m ∧ m≤(347/100)*D ∧ D≤(43/100)*m ∧ t≤(289/100)*D := by
  let l := a+b-2
  let s := 2*l+t
  have hbP : 0<b := by linarith
  have hL : b≤l := by dsimp [l]; linarith
  have hLu : l≤b+22 := by dsimp [l]; linarith
  have hP : 0<s := by dsimp [s]; linarith
  have hc : (1717/10000:ℝ)≤t/s := by apply (le_div_iff₀ hP).mpr; dsimp [s]; linarith
  have hd : (1717/10000)*b≤b*t/s := calc
    _ = b*(1717/10000) := by ring
    _ ≤ b*(t/s) := mul_le_mul_of_nonneg_left hc hbP.le
    _ = _ := (mul_div_assoc _ _ _).symm
  change b*t/s-2<D at hlo
  change D<b*t/s+2/a at hhi
  have hDlow : 101<D := by linarith
  have hm : 350<m := by linarith
  have hRatio : m≤(347/100)*D := by linarith
  have htDen : t/s≤(3/11:ℝ) := by apply (div_le_iff₀ hP).mpr; dsimp [s]; linarith
  have hBt : b*t/s≤(3/11)*b := calc
    _ = b*(t/s) := mul_div_assoc _ _ _
    _ ≤ b*(3/11) := mul_le_mul_of_nonneg_left htDen hbP.le
    _ = _ := by ring
  have hi : 2/a≤(2/13:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hDu : D≤(273/1000)*b := by linarith only [hhi,hBt,hi,hb]
  have hmD : D≤(43/100)*m := by linarith only [hD,hDu,hbP]
  have hMul : b*t<(D+2)*s :=
    (div_lt_iff₀ hP).mp (show b*t/s<D+2 by linarith)
  have hsB : s≤(847/300)*b := by dsimp [s]; linarith
  have hT : t<(D+2)*(847/300) := by
    apply lt_of_mul_lt_mul_left _ hbP.le
    calc
      _ < (D+2)*s := hMul
      _ ≤ (D+2)*((847/300)*b) := mul_le_mul_of_nonneg_left hsB (by linarith)
      _ = _ := by ring
  exact ⟨hDlow,hm,hRatio,hmD,by linarith⟩

/-- Remaining upper-seam scalar tests after its literal division,
not including the projection, residue avoidance, or actual minor. -/
theorem upper_seam_terminal_scalar148 {a b t m D Δ l q p K P N sl v z r₁ r₂ d : ℝ}
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b)
    (ht : t≤a+b-8)
    (hD : D=2*m-b) (hDm : (262/1000)*b<D) (hDhi : D<b/3+2/a)
    (hDelta : Δ<(105/1000)*b)
    (hL : (3/4)*m≤l) (hq : q≤12) (hq0 : 0≤q) (hp : p≤m+1)
    (hK : K≤b-m)
    (hP : P=p+v) (hN : (a-2)*m-2≤N)
    (hsl : sl≤(2*(a+b-2)+t)/a+1)
    (hv : v≤1) (hz : z≤1) (hz0 : 0≤z)
    (hR₁ : r₁≤D+2) (hR₂ : 0≤r₂)
    (hKd : K-d≤Δ+2) :
    let δ := N-p-q-v-z-sl
    2*P≤5*(l-q-z) ∧ (a-3)*K≤δ ∧
    0<δ-r₁-q*(K-d-1)-z*(K-r₂-1) := by
  let δ := N-p-q-v-z-sl
  have haP : 0<a := by linarith
  have hMb : (631/1000)*b<m := by linarith only [hD,hDm]
  have hmP : 0<m := by linarith
  have hmB : m≤b := by
    have he : 2/a≤(2/13:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
    linarith only [hD,hDhi,he,hb]
  have hDlt : D+2≤m := by linarith only [hD,hDhi,hmB,hMb,hb,
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha : (2:ℝ)/a≤2/13)]
  have hs : (2*(a+b-2)+t)/a≤(3*b+60)/13 := by
    calc
      _ ≤ (3*b+60)/a := by
        apply div_le_div_of_nonneg_right _ haP.le
        linarith
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by norm_num) ha
  have hsr : sl≤(385/1000)*m := by linarith only [hsl,hs,hMb,hb]
  have hg : (a-3)*m-(385/1000)*m-17≤δ := by unfold δ; linarith only [hN,hp,hq,hv,hz,hsr]
  have hk' : D≤m-K := by linarith only [hK,hD]
  have hall : (a-3)*D≤(a-3)*(m-K) :=
    mul_le_mul_of_nonneg_left hk' (by linarith)
  have hDg : 10*D≤(a-3)*D :=
    mul_le_mul_of_nonneg_right (by linarith) (show 0≤D by linarith only [hDm,hb])
  have hsmall : K-d-1≤(175/1000)*m := by linarith only [hKd,hDelta,hMb,hb]
  have hprod := mul_le_mul_of_nonneg_left hsmall hq0
  have hprod' : q*((175/1000)*m)≤12*((175/1000)*m) :=
    mul_le_mul_of_nonneg_right hq (by linarith)
  have hR : K-r₂-1≤m := by linarith only [hD,hK,hDm,hb,hR₂]
  have hZE : z*(K-r₂-1)≤m := calc
    _ ≤ z*m := mul_le_mul_of_nonneg_left hR hz0
    _ ≤ m := by linarith [mul_le_mul_of_nonneg_right hz hmP.le]
  have hG : 10*m≤(a-3)*m :=
    mul_le_mul_of_nonneg_right (by linarith) hmP.le
  refine ⟨by linarith only [hP,hv,hp,hL,hq,hz,hMb,hb],?_,?_⟩
  · nlinarith only [hg,hall,hDg,hDm,hmB,hb]
  · linarith only [hg,hG,hR₁,hDlt,hprod,hprod',hZE,hMb,hb]

/-- The exact third-axis count before any projection. -/
theorem upper_seam_third_lengths148 {a b t m D l bits : ℝ}
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b)
    (ht : 3*b≤4*t) (ht' : t≤a+b-8)
    (hD : D=2*m-b) (hM : 0≤m) (hL : l=a-2+t-D-bits)
    (hbit₀ : 0≤bits) (hbit₂ : bits≤2)
    (hlo : b*t/(2*(a+b-2)+t)-2<D)
    (hhi : D<b*t/(2*(a+b-2)+t)+2/a) :
    (3/4)*m≤l ∧ (t≤(17/20)*b → l≤(17/20)*m+32) := by
  let S := 2*(a+b-2)+t
  have hS : 0<S := by dsimp [S]; linarith
  have hbP : 0<b := by linarith
  have htP : 0≤t := by linarith
  have hp : 0<2+t/b := by positivity
  have haInv : 2/a≤(2/13:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  have hTb : t/b≤(1027/1000:ℝ) := by apply (div_le_iff₀ hbP).mpr; linarith
  have hTa : 0≤t*(a-2)/S := div_nonneg (mul_nonneg htP (by linarith)) hS.le
  have heq : t-D-(t/b)*m=t*(a-2)/S+(b*t/S-D)*(1+(t/b)/2) := by
    have hh : m=(D+b)/2 := by linarith
    rw [hh]
    dsimp [S]
    have hne : 2*(a+b-2)+t ≠ 0 := hS.ne'
    field_simp
    ring
  change b*t/S-2<D at hlo
  change D<b*t/S+2/a at hhi
  have hEx₁ : -(2/13:ℝ)*(1+(1027/1000:ℝ)/2)≤(b*t/S-D)*(1+(t/b)/2) := by
    have hF : 0≤1+(t/b)/2 := by linarith [div_nonneg htP hbP.le]
    have hf : -(2/13:ℝ)≤b*t/S-D := by linarith only [hhi,haInv]
    have hh := mul_le_mul_of_nonneg_right hf hF
    have hs := mul_le_mul_of_nonpos_left (show 1+(t/b)/2≤1+(1027/1000:ℝ)/2 by linarith) (show -(2/13:ℝ)≤0 by norm_num)
    exact hs.trans hh
  have htL : (3/4:ℝ)≤t/b := by apply (le_div_iff₀ hbP).mpr; linarith
  have hmL := mul_le_mul_of_nonneg_right htL hM
  constructor
  · linarith only [hL,hbit₂,ha,hTa,heq,hEx₁,hmL]
  · intro he
    have htU : t/b≤(17/20:ℝ) := (div_le_iff₀ hbP).mpr he
    have hTfrac : t/S≤(17/57:ℝ) := by apply (div_le_iff₀ hS).mpr; dsimp [S]; linarith
    have hTut : t*(a-2)/S≤(17/57:ℝ)*22 := calc
      _ = (t/S)*(a-2) := by ring
      _ ≤ (17/57:ℝ)*(a-2) := mul_le_mul_of_nonneg_right hTfrac (by linarith)
      _ ≤ _ := by linarith
    have hF : 0≤1+(t/b)/2 := by linarith [div_nonneg htP hbP.le]
    have hp := mul_le_mul_of_nonneg_right (show b*t/S-D≤2 by linarith) hF
    have hmU := mul_le_mul_of_nonneg_right htU hM
    linarith only [hL,hbit₀,ha',heq,hp,hTut,hmU,htU]

/-- Quotient control for the actual early/late seam shift. -/
theorem upper_seam_shift_quotient148 {a b t D C sh di q : ℝ}
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (ht : t≤a+b-8)
    (hD : (262/1000)*b<D)
    (hDi : D≤di) (hQ : q*di≤C+sh)
    (hOsc : C≤(1-1/a)*(2*b+t+a-4)+4)
    (hB : 0≤2*b+t+a-4) :
    (t≤(17/20)*b → sh=0 → q<11) ∧
    ((287/1000)*b<D → sh<D → q<12) := by
  have haP : 0<a := by linarith
  have hCoef : 1-1/a≤(23/24:ℝ) := by
    have hi : (1:ℝ)/24≤1/a := div_le_div_of_nonneg_left (by norm_num) haP ha'
    linarith
  have hOsc' := hOsc.trans (add_le_add ((mul_le_mul_of_nonneg_right hCoef hB)) (le_refl (4:ℝ)))
  constructor
  · intro htE hsh
    by_contra! h
    have hd : 0≤di := by linarith
    have hQ' := (mul_le_mul_of_nonneg_right h hd).trans hQ
    linarith only [hQ',hD,hDi,hOsc',hsh,htE,hb,ha']
  · intro hLate hsh
    by_contra! h
    have hd : 0≤di := by linarith
    have hQ' := (mul_le_mul_of_nonneg_right h hd).trans hQ
    linarith only [hQ',hLate,hDi,hOsc',hsh,ht,hb,ha']

/-- Late mixed donors satisfy both geometric-applicability inequalities
using the residues of the actual shared shift. The integral two-unit
gap is essential near the endpoint t=L-6. -/
theorem upper_seam_late_mixed_gate148 {m D u w b p q r d K : ℕ}
    (hD : 2*m=b+D)
    (hΔ : (3:ℝ)*((b:ℝ)-(m:ℝ))-(b:ℝ)>3/2)
    (hp : p+q+1=m+u) (hd : d=D+u+w)
    (hu : u≤1) (hw : w≤1)
    (hr : q+2≤r) (hK : K+m+w≤b+1) :
    2*d≤p+r ∧ K+d≤p+r := by
  have hR : (3:ℝ)*(m:ℝ)+1<2*(b:ℝ) := by linarith
  have hI : 3*m+1<2*b := by exact_mod_cast hR
  omega

/-- If the local rule needs more primary labels than available third
slots then the actual projected slot test forces a STRICT width gap. -/
theorem upper_seam_projected_strict148 {K l P n : ℕ}
    (hKN : n≤K) (hP : P*n≤K*l) (hl : l<P) (hn : 0<n) : n<K := by
  by_contra! hNo
  have hk : n=K := by omega
  subst K
  have hlt := Nat.mul_lt_mul_of_pos_right hl hn
  rw [Nat.mul_comm n l] at hP
  omega

/-- Exact terminal width of the nontrivial small-D profile. This
analytic bound uses the actual ceiling inequality and the congruence
e=ay-4h, not a sampled bound on b. -/
theorem small_D_last_profile148 {a b D y h e t : ℕ}
    (ha : 13≤a) (ha' : a≤24)
    (hD : D≤7) (hy : 1≤y) (hy' : y≤4)
    (he : e+4*h=a*y) (he0 : 0<e)
    (ht : t=2*D+y)
    (hGate : e*(2*b+(2*a-4+t))≤a*t*(2*a-4+t)) :
    b≤11505 := by
  have ht18 : t≤18 := by omega
  have hA : a*t≤432 := by
    exact (Nat.mul_le_mul ha' ht18).trans (by decide)
  have hS : 2*a-4+t≤62 := by omega
  by_cases h : 2≤e
  · have hu := Nat.mul_le_mul hA hS
    have hl := Nat.mul_le_mul_right (2*b+(2*a-4+t)) h
    omega
  have he1 : e=1 := by omega
  have hyc : y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
  rcases hyc with rfl | rfl | rfl | rfl
  · norm_num at he
    have ha21 : a≤21 := by omega
    have ht15 : t≤15 := by omega
    have hS53 : 2*a-4+t≤53 := by omega
    have hA315 := Nat.mul_le_mul ha21 ht15
    have hB := Nat.mul_le_mul hA315 hS53
    rw [he1,Nat.one_mul] at hGate
    omega
  · rw [he1] at he
    omega
  · rw [he1] at he
    have ha23 : a≤23 := by omega
    have ht17 : t≤17 := by omega
    have hS59 : 2*a-4+t≤59 := by omega
    have hA391 : a*t≤391 := (Nat.mul_le_mul ha23 ht17).trans (by decide)
    have hQ : a*t-1≤390 := by omega
    have hQ' := Nat.mul_le_mul hQ hS59
    by_cases hm : a*t=0
    · simp [hm,he1] at hGate
      omega
    · have hI : a*t=(a*t-1)+1 := by omega
      have hBase : a*t*(2*a-4+t)=(a*t-1)*(2*a-4+t)+(2*a-4+t) := by
        conv_lhs => rw [hI]
        rw [Nat.add_mul,Nat.one_mul]
      rw [he1,Nat.one_mul,hBase] at hGate
      omega
  · rw [he1] at he
    omega

#print axioms small_D_last_profile148

#print axioms upper_seam_late_mixed_gate148
#print axioms upper_seam_projected_strict148

#print axioms upper_seam_terminal_scalar148
#print axioms upper_seam_third_lengths148
#print axioms upper_seam_shift_quotient148

#print axioms lower_wide_repeated_margins148

#print axioms upper_smallwide_actual148

#print axioms upper_seam_nonadjacent_bits148
#print axioms small_D_wide_tail148

#print axioms upper_seam_common_margins148
#print axioms upper_seam_projected_width148
#print axioms upper_seam_residue_margin148
#print axioms upper_seam_D_integral148

#print axioms seam_owner_round148
#print axioms lower_wide_seam_partition148
end
end RectangularH3.SmallWide

