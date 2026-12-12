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
    push_cast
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
#print axioms not_adjacent
#print axioms split
end ResearchVerification.Friedland.RectH2.NarrowStrip
