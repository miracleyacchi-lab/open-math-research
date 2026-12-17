import SmallWideLocalSpecialize91
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.SmallWide
open Matrix MvPolynomial
open scoped Matrix BigOperators
variable {K J D : Type*} [Field K] [Infinite K] [Fintype J] [Fintype D] [DecidableEq J] [DecidableEq D]

/-- One common middle-column choice attains full regular-row rank at
every selected label in the isolated short-group specialization. -/
theorem common_linear_velocity91 (t : J → K) (ht : Function.Injective t)
    (w : D → J → K) (hw : LinearIndependent K w) (hz : ∀ k, ∑ j, w k j = 0) :
    ∃ Y : Matrix J (Option D) K,
      ∀ i, (Matrix.of (linearVelocityRows91 t w i)*Y).det ≠ 0 := by
  classical
  let Xmat : Matrix J (Option D) (MvPolynomial (J × Option D) K) :=
    fun j k => X (j,k)
  let B (i : J) : Matrix (Option D) (Option D) (MvPolynomial (J × Option D) K) :=
    Matrix.map (Matrix.of (linearVelocityRows91 t w i)) C * Xmat
  have eval_B (Y : Matrix J (Option D) K) (i : J) :
      eval (fun jk : J × Option D => Y jk.1 jk.2) (B i).det =
        (Matrix.of (linearVelocityRows91 t w i)*Y).det := by
    let ev := eval (fun jk : J × Option D => Y jk.1 jk.2)
    let A : Matrix (Option D) J K := Matrix.of (linearVelocityRows91 t w i)
    change ev (B i).det = (A*Y).det
    have ha : (A.map C).map ev = A := by
      ext j k
      change ev (C (A j k)) = A j k
      exact eval_C _
    have hxmat : Xmat.map ev = Y := by
      ext j k
      change ev (X (j,k)) = Y j k
      exact eval_X _
    have hm : (B i).map ev = A*Y := by
      change ((A.map C)*Xmat).map ev = A*Y
      rw [Matrix.map_mul,ha,hxmat]
    rw [ev.map_det]
    exact congrArg Matrix.det hm
  have hB (i : J) : (B i).det ≠ 0 := by
    intro h
    obtain ⟨Y,hY⟩ := linearVelocityRows_realize91 t ht w hw hz i (1 : Matrix (Option D) (Option D) K)
    have hb := eval_B Y i
    rw [h,map_zero,hY,Matrix.det_one] at hb
    exact zero_ne_one hb
  let F : MvPolynomial (J × Option D) K := ∏ i, (B i).det
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hB i
  have he : ∃ x : J × Option D → K, eval x F ≠ 0 := by
    by_contra! hh
    apply hF
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hh x
  obtain ⟨x,hx⟩ := he
  refine ⟨fun j k => x (j,k),fun i => ?_⟩
  intro hi
  apply hx
  change eval x (∏ a, (B a).det) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact (eval_B (fun j k => x (j,k)) i).trans hi

#print axioms common_linear_velocity91
end RectangularH3.SmallWide
