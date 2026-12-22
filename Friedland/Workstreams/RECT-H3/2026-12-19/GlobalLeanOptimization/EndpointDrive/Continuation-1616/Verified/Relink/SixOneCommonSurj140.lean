import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Simultaneous receiver opens on one common tuple, preserving a product
of all required chart-denominator and pivot nonvanishings. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open MvPolynomial Matrix
noncomputable section
variable {F : Type*} [Field F] [Infinite F] {P I J : Type*} [Fintype I] [Fintype J]

omit [Infinite F] in
theorem receiver_open_witness (M : Matrix I J (MvPolynomial P F)) (x : P → F)
    (hx : Function.Surjective (M.map (eval x)).mulVec) :
    ∃ Q : MvPolynomial P F, eval x Q≠0 ∧
      ∀ p : P → F, eval p Q≠0 → Function.Surjective (M.map (eval p)).mulVec := by
  classical
  let A := M.map (eval x)
  choose v hv using fun i : I => hx (Pi.single i 1)
  let B : Matrix J I F := Matrix.of fun j i => v i j
  have hab : A*B=1 := by
    ext i j
    have h := congrFun (hv j) i
    simpa [A,B,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm] using h
  let Q := (M*B.map (C : F →+* MvPolynomial P F)).det
  have eQ (p : P → F) : eval p Q=((M.map (eval p))*B).det := by
    have hB : (B.map (C : F →+* MvPolynomial P F)).map (eval p)=B := by ext; simp
    unfold Q
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hB]
  refine ⟨Q,?_,?_⟩
  · rw [eQ]
    change (A*B).det≠0
    rw [hab,Matrix.det_one]
    exact one_ne_zero
  ·
    intro p hp
    have hdet : ((M.map (eval p))*B).det≠0 := eQ p ▸ hp
    have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit)
    intro y
    obtain ⟨z,hz⟩ := hsurj y
    exact ⟨B.mulVec z, (Matrix.mulVec_mulVec z _ B).trans hz⟩

theorem normalized_common_receiver_open {G : Type*} [Fintype G]
    {Rows Cols : G → Type*} [∀ g, Fintype (Rows g)] [∀ g, Fintype (Cols g)]
    (M : ∀ g, Matrix (Rows g) (Cols g) (MvPolynomial P F))
    (each : ∀ g, ∃ p : P → F, Function.Surjective ((M g).map (eval p)).mulVec)
    {D : MvPolynomial P F} (hD : D≠0) :
    ∃ p : P → F, eval p D≠0 ∧ ∀ g, Function.Surjective ((M g).map (eval p)).mulVec := by
  classical
  choose p hp using each
  choose Q hQ hsurj using fun g => receiver_open_witness (M g) (p g) (hp g)
  have hQ' (g : G) : Q g≠0 := fun hz => hQ g (by simp [hz])
  have hprod : D*(∏ g,Q g)≠0 := mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr (fun g _ => hQ' g))
  have hex : ∃ z : P → F,eval z (D*(∏ g,Q g))≠0 := by
    by_contra! he
    exact hprod (MvPolynomial.funext fun z => by rw [he,map_zero])
  obtain ⟨z,hz⟩ := hex
  rw [map_mul,map_prod] at hz
  obtain ⟨hd,hqp⟩ := mul_ne_zero_iff.mp hz
  refine ⟨z,hd,fun g => hsurj g z ?_⟩
  exact Finset.prod_ne_zero_iff.mp hqp g (Finset.mem_univ g)

#print axioms receiver_open_witness
#print axioms normalized_common_receiver_open
end
end RectangularH3.FirstAxes.SixOne
