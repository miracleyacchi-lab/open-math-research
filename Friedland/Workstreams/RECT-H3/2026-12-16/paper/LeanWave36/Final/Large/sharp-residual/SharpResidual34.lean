import SharpMixed33

/-! The inequalities alone are not a geometric certificate. The first
    theorem below classifies their exact numerical projection at L≥16.
    No assertion of existence of a genuine relation is made here. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c r H M p L₀ E w : ℕ}

theorem slack34 (hs : Strict a b c) :
    expected a b c * L a b < deficit a b c * c + L a b + c := by
  let r := expected a b c
  let E := deficit a b c
  let t := L a b+c
  have hr : 0 < r := (expected_pos_lt_product hs).1
  have ha := hs.first
  have ht : 0 < t := by unfold t L;omega
  have he : t*(r-1) < a*b*c := by
    by_contra! hn
    apply Nat.not_le.mpr (show r-1 < r by omega)
    apply (ceilDiv_le_iff_le_mul (by omega : 0 < a+b+c-2)).mpr
    rwa [show a+b+c-2 = t by unfold t L;omega]
  have hab : a*b = r+E := (Nat.add_sub_of_le (expected_pos_lt_product hs).2.le).symm
  have h₁ : r*L a b+r*c = t*(r-1)+t := by
    rw [← Nat.mul_add,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hr,Nat.mul_comm t r]
  rw [hab,Nat.add_mul r E c] at he
  change r*L a b < E*c+L a b+c
  unfold t at he h₁
  omega

theorem residual_box34 (hs : Strict a b c) (ht : 16 ≤ L a b) :
    3*(a*b) ≤ L a b * L a b := by
  have he : a+b = L a b+2 := by have := hs.first;unfold L;omega
  have h : 4*(a*b) ≤ (a+b)*(a+b) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hs.ordered₁
    rw [hu]
    nlinarith
  rw [he] at h
  have h' := Nat.mul_le_mul_right (L a b) ht
  nlinarith

theorem residual_star34 (hs : Strict a b c) (ht : 16 ≤ L a b) (hc : L a b ≤ c)
    (hm : M ≤ 2*L a b/5) (H : ℕ) :
    2*(deficit a b c-H) ≤ (L a b-M)*(L a b-M+1) := by
  have h := residual_box34 hs ht
  have he := deficit_scale32 (q:=2) hs (by omega)
  let w := L a b-M
  have hw : 3*L a b ≤ 5*w := by unfold w;omega
  have h' := Nat.mul_le_mul hw hw
  rw [show 3*L a b*(3*L a b) = 9*(L a b*L a b) by ring,
    show 5*w*(5*w)=25*(w*w) by ring] at h'
  change 2*(deficit a b c-H) ≤ w*(w+1)
  rw [Nat.mul_succ]
  omega

private theorem residual_cancel34 (he : M < E) (hM : M ≤ L₀)
    (hr : M + c ≤ r) (hc : c < r) (hc' : 0 < c)
    (hE : L₀ < E) (h : r*L₀ < E*c+L₀+c)
    (hcase : M = r-c ∨ L₀+c ≤ M*L₀) :
    (L₀-M)*(r-M)<c*(E-M) := by
  rcases hcase with h₁|h₁
  · rw [show r-M = c by omega,Nat.mul_comm (L₀-M) c]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hc'
  · let w := L₀-M
    have hw : w+M = L₀ := Nat.sub_add_cancel hM
    have hcost := h₁.trans (Nat.mul_le_mul_left M (show L₀ ≤ r-c+w by omega))
    have h₁' : w*(r-M)+w*M=w*r := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : M≤r)]
    have h₂ : M*(r-c+w)+c*M=M*r+w*M := by
      rw [Nat.mul_add,Nat.mul_comm c M,Nat.mul_comm w M]
      have h₀ : M*(r-c)+M*c=M*r := by rw [← Nat.mul_add,Nat.sub_add_cancel hc.le]
      omega
    have h₃ : r*L₀=w*r+M*r := by rw [← Nat.add_mul,hw,Nat.mul_comm]
    have h₄ : c*(E-M)+c*M=E*c := by rw [← Nat.mul_add,Nat.sub_add_cancel he.le,Nat.mul_comm]
    change w*(r-M)<_
    omega

theorem sharp_projection34 (hs : Strict a b c) (ht : 16 ≤ L a b) (hc : L a b ≤ c) :
    (∃ H M, SharpWindow33 a b c H M) ↔ L a b < deficit a b c := by
  let r := expected a b c
  let E := deficit a b c
  let t := L a b
  constructor
  · rintro ⟨H,M,h⟩
    have h₁ := h.1.2.2.2.1
    have h₂ := h.2.2.1
    omega
  intro hE
  let d := min (r-c) (2*t/5)
  let w := t-d
  have hr : c < r := strict_labels28 hs
  have h₀ : r+E = a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hm : 0 < d ∧ d+c ≤ r ∧ d ≤ t ∧ d ≤ 2*t/5 := by unfold d t;omega
  have hcase : d = r-c ∨ t+c ≤ d*t := by
    by_cases h : r-c ≤ 2*t/5
    · exact Or.inl (min_eq_left h)
    right
    have h₁ : t ≤ 3*d := by unfold d;unfold t at *;omega
    have h₂ : 3*(a*b) ≤ t*t := residual_box34 hs ht
    have h₃ := Nat.mul_le_mul_right t h₁
    rw [Nat.mul_assoc] at h₃
    change t < E at hE
    omega
  have hle : E ≤ r := by
    have h : 2*E ≤ a*b := deficit_scale32 (q:=2) hs (by omega)
    omega
  have he : t < E := hE
  have hq : w*(r-d)<c*(E-d) := residual_cancel34 (by omega) hm.2.2.1
    hm.2.1 hr (by omega) he (slack34 hs) hcase
  have hstar := residual_star34 hs ht hc hm.2.2.2 d
  have hmov : c*d < d*w+r*d := (Nat.mul_lt_mul_of_pos_right hr hm.1).trans_le
    (Nat.le_add_left _ _)
  exact ⟨d,d,⟨hm.1,by omega,hm.1,le_rfl,hm.2.2.1,hmov⟩,hm.2.1,
    sharp_gap32 hm.2.1 hq,hq,hstar,sharp_star32 hle hm.2.1 hq hstar⟩

theorem grid_low34 (hs : Strict a b c) (hc : L a b ≤ c)
    (he : deficit a b c ≤ L a b) : GridSpan a b c (expected a b c) := by
  apply grid_of_long_sharp33 hs hc
  intro H M hw
  have h₁ := hw.1.2.2.2.1
  have h₂ := hw.2.2.1
  omega

#print axioms grid_low34
#print axioms slack34
#print axioms residual_box34
#print axioms residual_star34
#print axioms sharp_projection34
end
end RectangularH3.FortyEight
