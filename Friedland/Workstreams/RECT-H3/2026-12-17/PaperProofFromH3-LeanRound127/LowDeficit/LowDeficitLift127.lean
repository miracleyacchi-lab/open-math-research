import LowDeficitProjection127
import NodalPlateau

/-! Truth at the penultimate plateau is genuine geometry. Only the remaining
endpoint outputs are arguments to the final wrapper. -/
namespace RectangularH3.LowDeficit127
open scoped Nat

/-- No endpoint witness or rank hypothesis is used in this verified band. -/
theorem actual_grid_through_penultimate {a b c : Nat} (h : Strict a b c)
    (hE : deficit a b c ≤ L a b + 1) :
    GridSpan a b c (expected a b c) :=
  Nodal.penultimate_grid h hE

/-- Residual proof interface: the witness may be at the true maximum
or, for example, the last point before THIRD's separately handled tail.
Its type is actual GridSpan at the fixed critical count. -/
def NeedWitnesses : Prop :=
  ∀ {a b c e : Nat}, 13 ≤ a → a ≤ b → L a b+1 < e → e ≤ 3*b →
    0 < a*b-e → liveLo a b e ≤ c → c ≤ liveHi a b e →
    ∃ d, c ≤ d ∧ d ≤ liveHi a b e ∧ GridSpan a b d (a*b-e)

theorem row3_of_actual_witnesses (H : NeedWitnesses) {a b c : Nat}
    (h : Strict a b c) (ha : 13 ≤ a) (hE : deficit a b c ≤ 3*b) :
    GridSpan a b c (expected a b c) := by
  by_cases hsmall : deficit a b c ≤ L a b+1
  · exact actual_grid_through_penultimate h hsmall
  let e := deficit a b c
  have hlong := long_of_low_deficit h ha hE
  have hL : 3 ≤ L a b := by
    unfold L
    have := h.ordered₁
    omega
  have hgap : L a b+5 ≤ c := by omega
  have he : 0 < e := by dsimp [e]; omega
  have hRpos := expected_pos h
  have hden : 0 < a+b+c-2 := by have := h.ordered₁; have := h.ordered₂; omega
  have r_le : expected a b c ≤ a*b := by
    unfold expected
    apply (_root_.ceilDiv_le_iff_le_mul hden).mpr
    rw [Nat.mul_comm (a+b+c-2)]
    exact Nat.mul_le_mul_left (a*b) (by have := h.ordered₁; omega)
  have hR : 0 < a*b-e := by unfold e deficit; omega
  obtain ⟨hl,hh⟩ := (live_iff ha h.ordered₁ he hR).mp ⟨h,hgap,rfl⟩
  obtain ⟨d,hcd,hd,hw⟩ := H ha h.ordered₁ (by omega) hE hR hl hh
  exact concrete_grid_from_live_point ha h.ordered₁ he hR hl hcd hd hw

/-- Convenient special case where all residual witnesses were stored at
the upper critical endpoint. -/
def NeedEndpoints : Prop :=
  ∀ {a b e : Nat}, 13 ≤ a → a ≤ b → L a b+1 < e → e ≤ 3*b →
    0 < a*b-e → liveLo a b e ≤ liveHi a b e →
    GridSpan a b (liveHi a b e) (a*b-e)

theorem row3_of_actual_endpoints (H : NeedEndpoints) {a b c : Nat}
    (h : Strict a b c) (ha : 13 ≤ a) (hE : deficit a b c ≤ 3*b) :
    GridSpan a b c (expected a b c) := by
  apply row3_of_actual_witnesses ?_ h ha hE
  intro a' b' c' e' ha' hab' hlow hhigh hR hlo hhi
  exact ⟨liveHi a' b' e',hhi,le_rfl,H ha' hab' hlow hhigh hR (hlo.trans hhi)⟩

#print axioms actual_grid_through_penultimate
#print axioms row3_of_actual_witnesses
#print axioms row3_of_actual_endpoints
end RectangularH3.LowDeficit127
