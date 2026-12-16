import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Splitting off basis marks as coefficients preserves full algebraic
    independence of all remaining marks. No count of basis coordinates
    is charged to the arbitrary moving cut. -/
namespace RectangularH3.FortyEight
open Set Algebra AlgebraicIndependent
variable {K E A I : Type*} [CommRing K] [Field E] [Algebra K E]

set_option maxHeartbeats 480000 in
theorem basis_shift27 (s : Set I) (z : I → A → E)
    (hz : AlgebraicIndependent K (fun i : I × A => z i.1 i.2)) :
    AlgebraicIndependent (Algebra.adjoin K (range fun t : s × A => z t.1.val t.2))
      (fun t : ↥(sᶜ) × A => z t.1.val t.2) := by
  let T := {t : I × A | t.1 ∈ s}
  let y : I × A → E := fun i => z i.1 i.2
  have h : y '' T = range fun t : s × A => z t.1.val t.2 := by
    ext v
    constructor
    · rintro ⟨⟨i,j⟩,hi,rfl⟩
      exact ⟨(⟨i,hi⟩,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨(i.val,j),i.property,rfl⟩
  rw [← h]
  have hi := ((AlgebraicIndependent.iff_adjoin_image (R := K) (x := y) T).mp hz).2
  let e : ↥(sᶜ) × A → ↥(Tᶜ) := fun t => ⟨(t.1.val,t.2),t.1.property⟩
  exact hi.comp e (fun u v he => Prod.ext
    (Subtype.ext (congrArg (fun q : ↥(Tᶜ) => q.val.1) he))
    (congrArg (fun q : ↥(Tᶜ) => q.val.2) he))

#print axioms basis_shift27
end RectangularH3.FortyEight
