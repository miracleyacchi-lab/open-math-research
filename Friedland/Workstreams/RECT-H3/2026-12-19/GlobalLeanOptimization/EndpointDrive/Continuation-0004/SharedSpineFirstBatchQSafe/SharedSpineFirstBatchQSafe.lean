import SharedSpineFirstBatchPosition
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial LinearMap
/-- Replacing the first batch by its *original* companion-frame shear does
not lose any nonzero polynomial guard in the other free affine parameters. -/
theorem first_batch_actual_shear_qsafe
    {K I Y D Z : Type} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
    [Fintype Y] [DecidableEq Y]
    (sel : I ↪ Y) (r : I → Y → K) (a : I → D → K) (hr : LinearIndependent K r)
    (Q : MvPolynomial ((I × (Y ⊕ D)) ⊕ Z) K) (hQ : Q ≠ 0) :
    ∃ (E : (Y → K) ≃ₗ[K] (Y → K)) (C : (Y → K) →ₗ[K] (D → K))
      (z : Z → K),
      eval (Sum.elim (fun j : I × (Y ⊕ D) =>
        j.2.elim (E (r j.1)) (a j.1 + C (r j.1))) z) Q ≠ 0 := by
  classical
  let P : Matrix I I (MvPolynomial ((I × (Y ⊕ D)) ⊕ Z) K) :=
    fun i j => X (Sum.inl (i,Sum.inl (sel j)))
  let w : ((I × (Y ⊕ D)) ⊕ Z) → K :=
    Sum.elim (fun j => j.2.elim (fun y => if y = sel j.1 then 1 else 0) 0) 0
  have hP : P.map (eval w) = 1 := by
    ext i j
    change eval w (X (Sum.inl (i,Sum.inl (sel j)))) = (1 : Matrix I I K) i j
    rw [eval_X]
    simp [w,Matrix.one_apply,sel.injective.eq_iff,eq_comm]
  have hPdet : P.det ≠ 0 := by
    intro h
    have hd : eval w P.det = (P.map (eval w)).det := (eval w).map_det P
    rw [h,map_zero,hP,Matrix.det_one] at hd
    exact zero_ne_one hd
  obtain ⟨x,hx⟩ : ∃ x, eval x (Q * P.det) ≠ 0 := by
    by_contra! hh
    exact (mul_ne_zero hQ hPdet) (MvPolynomial.funext fun x => (hh x).trans (map_zero _).symm)
  rw [map_mul,mul_ne_zero_iff] at hx
  let rr : I → Y → K := fun i y => x (Sum.inl (i,Sum.inl y))
  let aa : I → D → K := fun i d => x (Sum.inl (i,Sum.inr d))
  let F : (Y → K) →ₗ[K] (I → K) := LinearMap.funLeft K K sel
  have hp : IsUnit (P.map (eval x)) := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    have hd : eval x P.det = (P.map (eval x)).det := (eval x).map_det P
    rw [← hd]
    exact isUnit_iff_ne_zero.mpr hx.2
  have hrr : LinearIndependent K rr := by
    apply LinearIndependent.of_comp F
    have hh : (fun i => F (rr i)) = (P.map (eval x)).row := by
      funext i j
      change x (Sum.inl (i,Sum.inl (sel j))) = eval x (X (Sum.inl (i,Sum.inl (sel j))))
      rw [eval_X]
    change LinearIndependent K (fun i => F (rr i))
    rw [hh]
    exact Matrix.linearIndependent_rows_of_isUnit hp
  obtain ⟨E,C,hEC⟩ := first_batch_covector_position r rr a aa hr hrr
  let z : Z → K := x ∘ Sum.inr
  have heq : Sum.elim (fun j : I × (Y ⊕ D) =>
        j.2.elim (E (r j.1)) (a j.1 + C (r j.1))) z = x := by
    funext t
    rcases t with ⟨i,y|d⟩|t
    · exact congrFun (hEC i).1 y
    · exact congrFun (hEC i).2 d
    · rfl
  exact ⟨E,C,z,heq.symm ▸ hx.1⟩
#print axioms first_batch_actual_shear_qsafe
end RectangularH3.SharedSpine
