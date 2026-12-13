import ResearchVerification.Friedland.RectH2.LocalParameters

/-! Exact arithmetic of the two-block split in paper §6.
The strict strip is 26b < 15r and 4r < 7b. -/
namespace ResearchVerification.Friedland.RectH2.NarrowStrip

open scoped Nat
open LocalParameters

theorem rank_budget (b c : ℕ) :
    3*b*c ≤ (b+c+1)*expected b c := by
  rw [expected_eq]
  exact (ceilDiv_le_iff_le_mul (by omega : 0 < b+c+1)).mp le_rfl

theorem adjacent_rank_upper (b : ℕ) :
    expected b (b+1) ≤ (3*b+1)/2 := by
  rw [expected_eq]
  apply (ceilDiv_le_iff_le_mul (by omega : 0 < b+(b+1)+1)).mpr
  have h : 3*b ≤ 2*((3*b+1)/2) := by omega
  calc
    3*b*(b+1) ≤ (2*((3*b+1)/2))*(b+1) := Nat.mul_le_mul_right _ h
    _ = (b+(b+1)+1)*((3*b+1)/2) := by ring

/-- The ceiling forces K=2r-3b≥s when s≥2, using exactly the
strict product gap of the original paper. -/
theorem width_gap_le (b c r : ℕ)
    (hs : 2 ≤ c-b) (hc : c < 2*(b-1))
    (hr : 3*b*c ≤ (b+c+1)*r) :
    c-b ≤ 2*r-3*b := by
  let s := c-b
  have hs₂ : 2 ≤ s := hs
  have hcs : c=b+s := by dsimp [s]; omega
  have hbs : s+1 < b := by omega
  change s ≤ 2*r-3*b
  by_contra! hbad
  have hl : (2:ℤ)*(r:ℤ) ≤ 3*(b:ℤ)+s-1 := by omega
  have hcz : (c:ℤ)=(b:ℤ)+s := by exact_mod_cast hcs
  have hrz : 3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*r := by exact_mod_cast hr
  have hden : 0 ≤ 2*(b:ℤ)+s+1 := by positivity
  have hu := mul_le_mul_of_nonneg_right hl hden
  have hsp : 0 < (s:ℤ)-1 := by omega
  have hbp : 0 < (b:ℤ)-s-1 := by omega
  have hgap := mul_pos hsp hbp
  rw [hcz] at hrz
  nlinarith [hu,hgap]

/-- Original f1228468 §5: an upper bound for the exact ceiling
throughout the admissible rectangular range. -/
theorem rank_le_two_b_sub_one (b c : ℕ) (hb : 5 ≤ b)
    (hc : c < 2*(b-1)) : expected b c ≤ 2*b-1 := by
  rw [expected_eq]
  apply (ceilDiv_le_iff_le_mul (by omega : 0 < b+c+1)).mpr
  have hgap : 0 ≤ ((b:ℤ)+1)*(2*(b:ℤ)-3-(c:ℤ)) :=
    mul_nonneg (by positivity) (by omega)
  have hpos : 0 ≤ 2*(b:ℤ)+2 := by positivity
  have H : 3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*(2*(b:ℤ)-1) := by
    nlinarith only [hgap,hpos]
  have hcast : ((2*b-1:ℕ):ℤ)=2*(b:ℤ)-1 := by omega
  rw [← hcast] at H
  exact_mod_cast H

/-- The owner count is strictly larger than the third width. -/
theorem rank_gt_width (b c : ℕ) (hb : 5 ≤ b) (hbc : b < c)
    (hc : c < 2*(b-1)) : c < expected b c := by
  by_contra! h
  have hr : 3*b*c ≤ (b+c+1)*expected b c := rank_budget b c
  have H : 3*b*c ≤ (b+c+1)*c :=
    hr.trans (Nat.mul_le_mul_left _ h)
  have Hz : 3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*c := by exact_mod_cast H
  have hgap : 0 < (c:ℤ)*(2*(b:ℤ)-(c:ℤ)-1) :=
    mul_pos (by omega) (by omega)
  nlinarith only [Hz,hgap]

/-- Strict right defect J=3c-2r>0 away from adjacent width. The
integer ceiling is handled without an approximation to r. -/
theorem rank_lt_three_halves_width (b c : ℕ) (hb : 5 ≤ b)
    (hbc : b+1 < c) : 2*expected b c < 3*c := by
  let k := (3*c-1)/2
  have hk : 3*c ≤ 2*k+2 := by dsimp [k]; omega
  have hmul : ((b:ℤ)+c+1)*(3*(c:ℤ)-2) ≤
      ((b:ℤ)+c+1)*(2*(k:ℤ)) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hgap : 0 ≤ 3*(c:ℤ)*((c:ℤ)-(b:ℤ)-2) :=
    mul_nonneg (by positivity) (by omega)
  have hpos : 0 ≤ 7*(c:ℤ)-2*(b:ℤ)-2 := by omega
  have H : 3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*(k:ℤ) := by
    nlinarith only [hmul,hgap,hpos]
  have Hn : 3*b*c ≤ (b+c+1)*k := by exact_mod_cast H
  have hr : expected b c ≤ k := by
    rw [expected_eq]
    exact (ceilDiv_le_iff_le_mul (by omega : 0 < b+c+1)).mpr Hn
  dsimp [k] at hr
  omega

/-- The exact direct-chart budgets used in the original outside-strip
proof, including the cross-multiplied ratio u/K ≤ 2R/J. -/
theorem direct_nonadjacent_budget (b c : ℕ) (hb : 5 ≤ b)
    (hbc : b+1 < c) (hc : c < 2*(b-1)) :
    let r := expected b c
    0 < leftU b r ∧ leftU b r < leftL b r ∧
      0 < rightR c r ∧ rightR c r < rightV c r ∧
      leftU b r*rightJ c r ≤ 2*rightR c r*leftK b r ∧
      0 ≤ slack b c r r := by
  let r := expected b c
  have hu := rank_le_two_b_sub_one b c hb hc
  have hR := rank_gt_width b c hb (by omega) hc
  have hJ := rank_lt_three_halves_width b c hb hbc
  have hbudget := rank_budget b c
  have hk := width_gap_le b c r (by omega) hc hbudget
  change r ≤ 2*b-1 at hu
  change c < r at hR
  change 2*r < 3*c at hJ
  have hkz : (c:ℤ)-b ≤ 2*(r:ℤ)-3*b := by omega
  have huz : 0 < 2*(b:ℤ)-r := by omega
  have hKz : 0 < 2*(r:ℤ)-3*b := by omega
  have hRz : 2*(b:ℤ)-r ≤ (r:ℤ)-c := by omega
  have hJz : 3*(c:ℤ)-2*r ≤ 2*(2*(r:ℤ)-3*b) := by omega
  have H1 := mul_le_mul_of_nonneg_left hJz (le_of_lt huz)
  have H2 := mul_le_mul_of_nonneg_right hRz
    (show 0 ≤ 2*(2*(r:ℤ)-3*b) by omega)
  have hs : 3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*r := by exact_mod_cast hbudget
  change 0 < leftU b r ∧ leftU b r < leftL b r ∧
    0 < rightR c r ∧ rightR c r < rightV c r ∧
    leftU b r*rightJ c r ≤ 2*rightR c r*leftK b r ∧
    0 ≤ slack b c r r
  simp only [leftK,rightJ,leftU,leftL,rightR,rightV,slack]
  refine ⟨huz,by omega,by omega,by omega,?_,?_⟩
  · nlinarith only [H1,H2]
  · nlinarith only [hs]

/-- No admissible adjacent width lies in the narrow strip. -/
theorem not_adjacent {b c : ℕ} (hb : 5 ≤ b) (hbc : b < c)
    (hl : 26*b < 15*expected b c) : 2 ≤ c-b := by
  by_contra! h
  have he : c=b+1 := by omega
  rw [he] at hl
  have H := adjacent_rank_upper b
  omega

/-- Uniform split, preserving the number of points and both widths.
The actual-factor rank theorems will consume the two NarrowCharts;
this theorem itself introduces no geometric hypotheses. -/
theorem split (b c : ℕ) (hb : 5 ≤ b) (hbc : b < c)
    (hc : c < 2*(b-1))
    (hl : 26*b < 15*expected b c) (hupp : 4*expected b c < 7*b) :
    let r := expected b c
    ∃ T₁ T₂ p₁ p₂ : ℕ,
      T₁+T₂=c ∧ p₁+p₂=r ∧
      T₁=b+1 ∧ T₂=c-b-1 ∧ p₁=b+(2*b-r) ∧ p₂=2*r-3*b ∧
      slack b T₁ r p₁=0 ∧
      slack b T₂ r p₂=(r:ℤ)*((b:ℤ)+c+1)-3*(b:ℤ)*c ∧
      NarrowChart b T₁ r p₁ ∧ NarrowChart b T₂ r p₂ := by
  let r := expected b c
  let s := c-b
  let u := 2*b-r
  let K := 2*r-3*b
  let T₁ := b+1
  let T₂ := s-1
  let p₁ := b+u
  let p₂ := K
  have hl' : 26*b < 15*r := hl
  have hu' : 4*r < 7*b := hupp
  have hr : 3*b*c ≤ (b+c+1)*r := rank_budget b c
  have hs : 2 ≤ s := not_adjacent hb hbc hl
  have hk : s ≤ K := width_gap_le b c r hs hc hr
  have hcs : b+s=c := by dsimp [s]; omega
  have hu : u+r=2*b := by dsimp [u]; omega
  have hu₂ : 2 ≤ u := by dsimp [u]; omega
  have hK : K+3*b=2*r := by dsimp [K]; omega
  have hT : T₁+T₂=c := by dsimp [T₁,T₂]; omega
  have hp : p₁+p₂=r := by dsimp [p₁,p₂]; omega
  have hT1 : 0 < T₁ := by dsimp [T₁]; omega
  have hT2 : 0 < T₂ := by dsimp [T₂]; omega
  have hp1 : T₁ < p₁ := by dsimp [T₁,p₁]; omega
  have hp2 : T₂ < p₂ := by dsimp [T₂,p₂]; omega
  have hzu : (u:ℤ)=2*(b:ℤ)-r := by omega
  have hslack1 : slack b T₁ r p₁=0 := by
    unfold slack
    dsimp [T₁,p₁]
    rw [hzu]
    ring
  have hTz : (T₁:ℤ)+T₂=c := by exact_mod_cast hT
  have hpz : (p₁:ℤ)+p₂=r := by exact_mod_cast hp
  have hsum : slack b T₁ r p₁+slack b T₂ r p₂ =
      (r:ℤ)*((b:ℤ)+c+1)-3*(b:ℤ)*c := by
    unfold slack
    calc
      _ = ((r:ℤ)-3*(b:ℤ))*((T₁:ℤ)+T₂)+
          ((p₁:ℤ)+p₂)*((b:ℤ)+1) := by ring
      _ = _ := by rw [hTz,hpz]; ring
  have hslack2 : slack b T₂ r p₂ =
      (r:ℤ)*((b:ℤ)+c+1)-3*(b:ℤ)*c := by
    rw [hslack1,zero_add] at hsum
    exact hsum
  have hrz : 3*(b:ℤ)*c ≤ ((b:ℤ)+c+1)*r := by exact_mod_cast hr
  have hS2 : 0 ≤ slack b T₂ r p₂ := by
    rw [hslack2]
    nlinarith only [hrz]
  have hchart (T p : ℕ) (ht : 0 < T) (hpgt : T < p) (hple : p ≤ r)
      (hS : 0 ≤ slack b T r p)
      (hfree : 7*b-4*r ≤ r-p) : NarrowChart b T r p := by
    refine ⟨ht,hpgt,hple,hS,?_,?_,?_,?_,?_,?_,?_⟩
    · change 0 < 2*(b:ℤ)-(r:ℤ)
      omega
    · change 2*(b:ℤ)-(r:ℤ) < (r:ℤ)-b
      omega
    · change 2*(b:ℤ)-(r:ℤ) < ((r:ℤ)-b)-(2*(b:ℤ)-r)
      omega
    · change 0 < (((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r)
      omega
    · change 0 < (2*(b:ℤ)-r)-((((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r))
      omega
    · change 3*((2*(b:ℤ)-r)-((((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r))) ≤
        (((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r)
      omega
    · change (2*(b:ℤ)-r)-((((r:ℤ)-b)-(2*(b:ℤ)-r))-(2*(b:ℤ)-r)) ≤ (r:ℤ)-p
      omega
  have hf1 : 7*b-4*r ≤ r-p₁ := by dsimp [p₁]; omega
  have hf2 : 7*b-4*r ≤ r-p₂ := by dsimp [p₂]; omega
  refine ⟨T₁,T₂,p₁,p₂,hT,hp,rfl,rfl,rfl,rfl,hslack1,hslack2,?_,?_⟩
  · exact hchart T₁ p₁ hT1 hp1 (by omega) (by simp only [hslack1, le_refl]) hf1
  · exact hchart T₂ p₂ hT2 hp2 (by omega) hS2 hf2

#print axioms rank_budget
#print axioms adjacent_rank_upper
#print axioms width_gap_le
#print axioms rank_le_two_b_sub_one
#print axioms rank_gt_width
#print axioms rank_lt_three_halves_width
#print axioms direct_nonadjacent_budget
#print axioms not_adjacent
#print axioms split
end ResearchVerification.Friedland.RectH2.NarrowStrip
