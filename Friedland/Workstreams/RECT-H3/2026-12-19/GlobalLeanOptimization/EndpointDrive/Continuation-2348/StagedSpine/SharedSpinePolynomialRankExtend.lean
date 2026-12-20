import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.SharedSpine
open Matrix Polynomial LinearMap Module

/-- Rank bounds for the actual polynomial normal continue across exceptional
pivots. A violation would give a nonzero compressed determinant using a
left/right inverse in the range at that point, contradicting infinitely many
regular samples. -/
theorem polynomial_matrix_rank_bound_of_infinite
    {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (N : Matrix I J K[X]) (p : ℕ) (S : Set K) (hS : S.Infinite)
    (h : ∀ t ∈ S, (N.map (Polynomial.evalRingHom t)).rank ≤ p) :
    ∀ t, (N.map (Polynomial.evalRingHom t)).rank ≤ p := by
  classical
  intro t₀
  let M := N.map (Polynomial.evalRingHom t₀)
  change M.rank ≤ p
  by_contra! hbad
  let T := M.toLin'
  let W := LinearMap.range T
  let n := finrank K W
  let e : W ≃ₗ[K] (Fin n → K) := (Module.finBasis K W).equivFun
  obtain ⟨L₀,hL₀⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨R₀,hR₀⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let L := (e.toLinearMap.comp L₀).toMatrix'
  let R := (R₀.comp e.symm.toLinearMap).toMatrix'
  have hI : L * M * R = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_one]
    change ((L.toLin'.comp T).comp R.toLin') = LinearMap.id
    dsimp only [L,R]
    rw [Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    change e (L₀ (T (R₀ (e.symm v)))) = v
    have hR (w : W) : T (R₀ w) = w.val := congrArg Subtype.val (LinearMap.congr_fun hR₀ w)
    have hL (w : W) : L₀ w.val = w := LinearMap.congr_fun hL₀ w
    rw [hR,hL,e.apply_symm_apply]
  let Q := (L.map (Polynomial.C : K →+* K[X])) * N *
    (R.map (Polynomial.C : K →+* K[X]))
  have hQ (t : K) : Q.map (Polynomial.evalRingHom t) = L * N.map (Polynomial.evalRingHom t) * R := by
    unfold Q
    rw [Matrix.map_mul, Matrix.map_mul]
    have hL : (L.map (Polynomial.C : K →+* K[X])).map (Polynomial.evalRingHom t) = L := by
      ext i j; exact Polynomial.eval_C
    have hR : (R.map (Polynomial.C : K →+* K[X])).map (Polynomial.evalRingHom t) = R := by
      ext i j; exact Polynomial.eval_C
    rw [hL,hR]
  have hQdet : Q.det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hS.mono
    intro t ht
    change (Q.det).eval t = 0
    have he : Q.det.eval t = (Q.map (Polynomial.evalRingHom t)).det :=
      (Polynomial.evalRingHom t).map_det Q
    rw [he,hQ]
    by_contra! hn
    have h1 := Matrix.rank_of_det_ne_zero hn
    have hr := (Matrix.rank_mul_le_left (L * N.map (Polynomial.evalRingHom t)) R).trans
      ((Matrix.rank_mul_le_right L (N.map (Polynomial.evalRingHom t))).trans (h t ht))
    rw [h1,Fintype.card_fin] at hr
    exact Nat.not_lt_of_ge (show M.rank ≤ p from hr) hbad
  have hh : (Polynomial.evalRingHom t₀) Q.det = (Q.map (Polynomial.evalRingHom t₀)).det :=
    (Polynomial.evalRingHom t₀).map_det Q
  rw [hQdet,map_zero,hQ] at hh
  change 0 = (L*M*R).det at hh
  rw [hI,Matrix.det_one] at hh
  exact zero_ne_one hh

#print axioms polynomial_matrix_rank_bound_of_infinite
end RectangularH3.SharedSpine
