import ResearchVerification.Friedland.ThreeSliceAllWidths

/-! The arithmetic width-two anchor reduction for the literal Friedland H2.
The rank inequalities and finite cutoff are unconditional. The final
width induction deliberately retains the geometric growth implication and
the finite seed witnesses as hypotheses. -/

namespace ResearchVerification.Friedland.SquareWidthAnchors

open scoped Nat BigOperators

def expected (a m : ℕ) : ℕ := a*m*m ⌈/⌉ (a+m+m-2)

/-- The expected point count can grow by at most a when both long axes grow by two. -/
theorem expected_step_le (a m : ℕ) (ha : 2 ≤ a) (hm : 0 < m) :
    expected a (m+2) ≤ expected a m + a := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  let r := expected (b+2) m
  have hd : b+2*m > 0 := by omega
  have hd' : b+2*m+4 > 0 := by omega
  have hden : b+2+m+m-2 = b+2*m := by omega
  have hden' : b+2+(m+2)+(m+2)-2 = b+2*m+4 := by omega
  have h : (b+2)*m*m ≤ r*(b+2*m) := by
    dsimp [r, expected]
    rw [hden]
    simpa only [Nat.mul_comm] using
      (ceilDiv_le_iff_le_mul hd).mp (le_refl ((b+2)*m*m ⌈/⌉ (b+2*m)))
  unfold expected at ⊢
  rw [hden']
  change (b+2)*(m+2)*(m+2) ⌈/⌉ (b+2*m+4) ≤ r+(b+2)
  apply (ceilDiv_le_iff_le_mul hd').mpr
  have hc : (b+2)*(m+2)*(m+2)*(b+2*m) ≤
      (r+(b+2))*(b+2*m+4)*(b+2*m) := by
    calc
      _ ≤ (b+2)*(m+2)*(m+2)*(b+2*m)+(b+2)*b*b := Nat.le_add_right _ _
      _ = ((b+2)*m*m+(b+2)*(b+2*m))*(b+2*m+4) := by ring
      _ ≤ (r*(b+2*m)+(b+2)*(b+2*m))*(b+2*m+4) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)
      _ = _ := by ring
  by_contra! hbad
  have hbad' : (r+(b+2))*(b+2*m+4) < (b+2)*(m+2)*(m+2) := by
    simpa only [Nat.mul_comm] using hbad
  exact (not_lt_of_ge hc) (mul_lt_mul_of_pos_right hbad' hd)

/-- Exact rounding with a positive correction of at most one denominator. -/
theorem ceil_of_small_correction (N L C D : ℕ) (hD : 0 < D) (hC : 0 < C)
    (hCD : C ≤ D) (hEq : 4*N = L*D+C) :
    N ⌈/⌉ D = L/4+1 := by
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hD).mpr
    have hgap : L+1 ≤ 4*(L/4+1) := by omega
    have h1 : 4*N ≤ 4*((L/4+1)*D) := by
      calc
        _ = L*D+C := hEq
        _ ≤ L*D+D := Nat.add_le_add_left hCD _
        _ = (L+1)*D := by ring
        _ ≤ (4*(L/4+1))*D := Nat.mul_le_mul_right D hgap
        _ = _ := by ring
    rw [Nat.mul_comm D (L/4+1)]
    omega
  · by_contra! hn
    have hr : N ⌈/⌉ D ≤ L/4 := by omega
    have hN := (ceilDiv_le_iff_le_mul hD).mp hr
    rw [Nat.mul_comm D (L/4)] at hN
    have hgap : 4*(L/4) ≤ L := by omega
    have h1 : 4*N ≤ L*D := by
      calc
        _ ≤ 4*(L/4*D) := Nat.mul_le_mul_left 4 hN
        _ = (4*(L/4))*D := by ring
        _ ≤ L*D := Nat.mul_le_mul_right D hgap
    omega

/-- For a=b+2 and m=a+k this is the exact quotient formula in the
eventual tail, not a numerical approximation to the ceiling. -/
theorem expected_tail_formula (b k : ℕ) (hb : 0 < b)
    (h : (b+2)*b*b ≤ b+2*(b+2+k)) :
    expected (b+2) (b+2+k) = ((b+2)*(b+4+2*k))/4+1 := by
  unfold expected
  have hd : b+2+(b+2+k)+(b+2+k)-2 = b+2*(b+2+k) := by omega
  rw [hd]
  apply ceil_of_small_correction _ _ ((b+2)*b*b) _
  · omega
  · positivity
  · exact h
  · ring

/-- In the explicit tail the increase is exactly a. -/
theorem expected_step_eq_of_tail (a m : ℕ) (ha : 3 ≤ a) (hm : a ≤ m)
    (h : a*(a-2)*(a-2) ≤ a-2+2*m) :
    expected a (m+2) = expected a m + a := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = b+2+k := ⟨m-(b+2), by omega⟩
  have hb : 0 < b := by omega
  have hc : (b+2)*b*b ≤ b+2*(b+2+k) := by
    simpa only [Nat.add_sub_cancel] using h
  have hc' : (b+2)*b*b ≤ b+2*(b+2+(k+2)) := by omega
  have hw : b+2+k+2 = b+2+(k+2) := by omega
  rw [hw, expected_tail_formula b (k+2) hb hc', expected_tail_formula b k hb hc]
  rw [show (b+2)*(b+4+2*(k+2)) = (b+2)*(b+4+2*k)+4*(b+2) by ring]
  omega

/-- The actual expected point count meets the arithmetic threshold of the
width-two border theorem. This does not assert the geometric border theorem. -/
theorem expected_border_budget (a m : ℕ) (ha : 2 ≤ a) (hm : a ≤ m) :
    a*(2*m-a+2) ≤ 4*expected a m := by
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = b+2 := ⟨a-2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = b+2+k := ⟨m-(b+2), by omega⟩
  let D := b+2*(b+2+k)
  let r := expected (b+2) (b+2+k)
  have hD : 0<D := by
    dsimp [D]
    omega
  have hd : b+2+(b+2+k)+(b+2+k)-2 = D := by
    dsimp [D]
    omega
  have hn : (b+2)*(b+2+k)*(b+2+k) ≤ D*r := by
    dsimp [r, expected]
    rw [hd]
    exact (ceilDiv_le_iff_le_mul hD).mp le_rfl
  have hmul : ((b+2)*(b+4+2*k))*D ≤ (4*r)*D := by
    calc
      _ ≤ ((b+2)*(b+4+2*k))*D + (b+2)*b*b := Nat.le_add_right _ _
      _ = 4*((b+2)*(b+2+k)*(b+2+k)) := by
        dsimp [D]
        ring
      _ ≤ 4*(D*r) := Nat.mul_le_mul_left 4 hn
      _ = _ := by ring
  have h : 2*(b+2+k)-(b+2)+2 = b+4+2*k := by omega
  rw [h]
  change (b+2)*(b+4+2*k) ≤ 4*r
  by_contra! hbad
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hbad hD)

/-- Exact seeds on both parities: either of the first two widths, or a
strictly smaller increase than a relative to the preceding width. -/
def Anchor (a m : ℕ) : Prop :=
  a ≤ m ∧ (m < a+2 ∨ expected a m < expected a (m-2)+a)

/-- A coarse explicit bound on every required seed, valid uniformly in a.
A sharper bound is unnecessary for the induction. -/
theorem anchor_bounded (a m : ℕ) (ha : 3 ≤ a) (hs : Anchor a m) :
    m ≤ a+a*(a-2)*(a-2)+1 := by
  by_contra! hn
  have hp : a ≤ m-2 := by omega
  have hc : a*(a-2)*(a-2) ≤ a-2+2*(m-2) := by omega
  have he := expected_step_eq_of_tail a (m-2) ha hp hc
  have hw : m-2+2=m := by omega
  rw [hw] at he
  rcases hs.2 with h | h <;> omega

/-- Exact two-parity induction from the finite anchor set. -/
theorem all_widths_of_anchors (a : ℕ) (ha : 3 ≤ a) (P : ℕ → Prop)
    (hseed : ∀ m, Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → P m)
    (hstep : ∀ m, a ≤ m → expected a (m+2) = expected a m+a → P m → P (m+2)) :
    ∀ m, a ≤ m → P m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ham
    by_cases hs : Anchor a m
    · exact hseed m hs (anchor_bounded a m ha hs)
    · have hm : a+2 ≤ m := by
        by_contra! hh
        exact hs ⟨ham, Or.inl hh⟩
      have hp : a ≤ m-2 := by omega
      have hw : m-2+2=m := by omega
      have hle := expected_step_le a (m-2) (by omega) (by omega)
      rw [hw] at hle
      have hge : expected a (m-2)+a ≤ expected a m := by
        by_contra! hh
        exact hs ⟨ham, Or.inr hh⟩
      have he : expected a (m-2+2) = expected a (m-2)+a := by
        rw [hw]
        exact le_antisymm hle hge
      have H := hstep (m-2) hp he (ih (m-2) (by omega) hp)
      rwa [hw] at H

/-- The actual bounded integer factors, chosen before the arbitrary tensor.
This is the literal conclusion of the registered H2, not just a rank bound. -/
def BoundedSquare (a m : ℕ) : Prop :=
  let r := expected a m
  let D := 2*(a*m*m)+1
  ∃ x : Fin r → Fin a → Fin D,
  ∃ y : Fin r → Fin m → Fin D,
  ∃ z : Fin r → Fin m → Fin D,
    ∀ T : Fin a → Fin m → Fin m → ℂ,
      ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin m → ℂ,
      ∃ w : Fin r → Fin m → ℂ,
        ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- This is the exact target of H2 in the merged upstream reduction.
Only the a=3 component is supplied unconditionally here. -/
theorem literal_h2_of_finite_anchors
    (hseed : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 →
      Anchor a m → m ≤ a+a*(a-2)*(a-2)+1 → BoundedSquare a m)
    (hstep : ∀ a m, 4 ≤ a → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≤ m →
      expected a (m+2) = expected a m+a → BoundedSquare a m → BoundedSquare a (m+2)) :
    ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
      (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
      a ≠ 5 → a ≠ 6 → a ≠ 7 → BoundedSquare a m := by
  intro a m ha ham _ hexc h5 h6 h7
  by_cases he : a=3
  · subst a
    exact ThreeSliceAllWidths.official_three m ham hexc
  · have h4 : 4 ≤ a := by omega
    exact all_widths_of_anchors a ha (BoundedSquare a) (fun n => hseed a n h4 h5 h6 h7)
      (fun n => hstep a n h4 h5 h6 h7) m ham

#print axioms expected_step_le
#print axioms expected_step_eq_of_tail
#print axioms expected_border_budget
#print axioms all_widths_of_anchors
#print axioms literal_h2_of_finite_anchors

end ResearchVerification.Friedland.SquareWidthAnchors
