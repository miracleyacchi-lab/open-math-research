import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Lifting all receiver matrices from the same nonzero-denominator
polynomial limit to the same nonzero slope parameter. This is an exact
finite minor argument over an infinite field, not an appeal to numerics. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Polynomial
noncomputable section
variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

theorem cluster_limit_surj_open (M : Matrix I J (Polynomial F))
    (h0 : Function.Surjective (M.map (evalRingHom 0)).mulVec) :
    ∃ Q : Polynomial F,Q.eval 0=1 ∧
      ∀ η : F,Q.eval η≠0 → Function.Surjective (M.map (evalRingHom η)).mulVec := by
  classical
  let A := M.map (evalRingHom 0)
  choose v hv using fun i : I => h0 (Pi.single i 1)
  let B : Matrix J I F := Matrix.of fun j i => v i j
  have hab : A*B=1 := by
    ext i j
    have h := congrFun (hv j) i
    simpa [A,B,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm] using h
  let Q := (M*B.map (C : F →+* Polynomial F)).det
  have eQ (η : F) : Q.eval η=((M.map (evalRingHom η))*B).det := by
    have hB : (B.map (C : F →+* Polynomial F)).map (evalRingHom η)=B := by ext; simp
    change (evalRingHom η) (M*B.map (C : F →+* Polynomial F)).det=_
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hB]
  refine ⟨Q,?_,?_⟩
  · rw [eQ]
    change (A*B).det=1
    rw [hab,Matrix.det_one]
  · intro η hη
    have hdet : ((M.map (evalRingHom η))*B).det≠0 := eQ η ▸ hη
    have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
    intro y
    obtain ⟨z,hz⟩ := hsurj y
    exact ⟨B.mulVec z,(Matrix.mulVec_mulVec z _ B).trans hz⟩

variable [Infinite F]

theorem common_cluster_lift {G : Type*} [Fintype G]
    {Rows Cols : G → Type*} [∀ g,Fintype (Rows g)] [∀ g,Fintype (Cols g)]
    (M : ∀ g, Matrix (Rows g) (Cols g) (Polynomial F))
    (h0 : ∀ g,Function.Surjective ((M g).map (evalRingHom 0)).mulVec)
    (D : Polynomial F) (hD : D.eval 0≠0) :
    ∃ η : F,η≠0 ∧ D.eval η≠0 ∧
      ∀ g,Function.Surjective ((M g).map (evalRingHom η)).mulVec := by
  classical
  choose Q hQ hopen using fun g => cluster_limit_surj_open (M g) (h0 g)
  have hD' : D≠0 := by intro h; exact hD (by simp [h])
  have hQ' (g : G) : Q g≠0 := by
    intro h
    have hh := hQ g
    rw [h,eval_zero] at hh
    exact zero_ne_one hh
  let P := X * D * (∏ g,Q g)
  have hP : P≠0 := mul_ne_zero (mul_ne_zero X_ne_zero hD')
    (Finset.prod_ne_zero_iff.mpr fun g _ => hQ' g)
  have hex : ∃ η : F,P.eval η≠0 := by
    by_contra! he
    exact hP (Polynomial.zero_of_eval_zero P he)
  obtain ⟨η,hη⟩ := hex
  have hev : η*D.eval η*(∏ g,(Q g).eval η)≠0 := by simpa [P,eval_mul,eval_prod] using hη
  obtain ⟨hηD,hq⟩ := mul_ne_zero_iff.mp hev
  obtain ⟨hne,hd⟩ := mul_ne_zero_iff.mp hηD
  exact ⟨η,hne,hd,fun g => hopen g η (Finset.prod_ne_zero_iff.mp hq g (Finset.mem_univ g))⟩

#print axioms cluster_limit_surj_open
#print axioms common_cluster_lift
end
end RectangularH3.FirstAxes.SixOne
