import CoreFanFiberDensity198

/-! The h selected core rows need not span at every point of the
marked graph chart. A separate nonzero selected-row minor is kept
as a base guard in the simultaneous density argument. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial
variable {K X Y : Type*} [Field K]

theorem coreFan_fiber_withGate199
    (base : (Y → K) → Prop) (realize : (X → K) → (Y → K) → Prop)
    (_base_open : ∀ G : MvPolynomial Y K, G ≠ 0 → ∃ y, base y ∧ eval y G ≠ 0)
    (B : MvPolynomial Y K) (hB : B ≠ 0)
    (_fiber_open : ∀ y, base y → eval y B ≠ 0 → ∀ G : MvPolynomial X K, G ≠ 0 →
      ∃ x, realize x y ∧ eval x G ≠ 0)
    (P : MvPolynomial (X ⊕ Y) K) (hp : P ≠ 0) :
    ∃ x y, base y ∧ eval y B ≠ 0 ∧ realize x y ∧ eval (Sum.elim x y) P ≠ 0 := by
  let base' (y : Y → K) := base y ∧ eval y B ≠ 0
  have bOpen (G : MvPolynomial Y K) (hG : G ≠ 0) : ∃ y, base' y ∧ eval y G ≠ 0 := by
    obtain ⟨y,hy,hn⟩ := _base_open (B*G) (mul_ne_zero hB hG)
    rw [map_mul] at hn
    exact ⟨y,⟨hy,left_ne_zero_of_mul hn⟩,right_ne_zero_of_mul hn⟩
  obtain ⟨x,y,hy,hxy,hv⟩ := coreFan_fiber_density198 base' realize bOpen
    (fun y h => _fiber_open y h.1 h.2) P hp
  exact ⟨x,y,hy.1,hy.2,hxy,hv⟩

#print axioms coreFan_fiber_withGate199
end RectangularH3.FortyEight.SmallWide
