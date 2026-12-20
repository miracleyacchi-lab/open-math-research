import SharedSpineActualMaximalMark
import Mathlib.LinearAlgebra.Pi

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- The original three-arm equations are exactly radial and local pair
annihilation. This is the inverse direction needed to read native
conormals back into the raw maximality comparison. -/
theorem actual_original_normal_rows_of_annihilation {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ)
    (hR : ∀ (i : Fin r) (t : Fin c → ℂ), rawNormal N t (radial (x i) (y i)) = 0)
    (hP : ∀ (i : Fin r) (ρ : Vel a b), rawNormal N (z i)
      (pairD (x i) ρ.1 (y i) ρ.2) = 0) :
    originalNormalMatrix x y z *ᵥ N = 0 := by
  classical
  funext row
  rcases row with ⟨s, row⟩
  rcases row with i | j | k
  · have h := hP s ⟨Pi.single i 1, 0⟩
    rw [rawNormal_apply] at h
    change (∑ I : RawIndex a b c,
      (if i = I.1 then y s I.2.1 * z s I.2.2 else 0) * N I) = 0
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    rintro ⟨u,v,w⟩ _
    by_cases he : i = u
    · simp [he,pairD]
      ring
    · simp [he,eq_comm,pairD]
  · have h := hP s ⟨0, Pi.single j 1⟩
    rw [rawNormal_apply] at h
    change (∑ I : RawIndex a b c,
      (if j = I.2.1 then x s I.1 * z s I.2.2 else 0) * N I) = 0
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    rintro ⟨u,v,w⟩ _
    by_cases he : j = v
    · simp [he,pairD]
      ring
    · simp [he,eq_comm,pairD]
  · have h := hR s (Pi.single k 1)
    rw [rawNormal_apply] at h
    change (∑ I : RawIndex a b c,
      (if k = I.2.2 then x s I.1 * y s I.2.1 else 0) * N I) = 0
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    rintro ⟨u,v,w⟩ _
    by_cases he : k = w
    · simp [he,radial]
      ring
    · simp [he,eq_comm,radial]

#print axioms actual_original_normal_rows_of_annihilation
end RectangularH3.SharedSpine.Literal
