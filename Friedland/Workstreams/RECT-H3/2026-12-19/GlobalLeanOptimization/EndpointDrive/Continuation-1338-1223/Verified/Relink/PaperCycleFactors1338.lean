import PaperCycleOrbit1338
import Mathlib.LinearAlgebra.Matrix.Block
namespace RectangularH3.EvenDivisor
open Matrix Equiv Polynomial
open scoped BigOperators Classical
noncomputable section

/-- Exact determinant factorisation into nonempty orbit components, for the
unmodified original cyclic shift. -/
theorem cycle_det_factors1338 {I R : Type*} [Fintype I] [LinearOrder I]
    [CommRing R] (p : Perm I) (u : I→R) :
    (cycleColumnMatrix1338 p u).det=
      ∏ j ∈ Finset.univ.image (cycleRep1338 p),
        (1+Equiv.Perm.sign (cycleBlockPerm1338 p j) •
          ∏ i : {i // cycleRep1338 p i=j},u i.val) := by
  classical
  have ht : (cycleColumnMatrix1338 p u).BlockTriangular (cycleRep1338 p) := by
    intro i j h
    have hne : i≠j := by rintro rfl; exact (lt_irrefl _ h)
    have hne' : i≠p j := by
      intro e
      rw [e,cycleRep_shift1338] at h
      exact (lt_irrefl _ h)
    simp [cycleColumnMatrix1338,hne,hne']
  rw [ht.det]
  apply Finset.prod_congr rfl
  intro j hj
  have hb : ∃ x : I,cycleRep1338 p x=j := by
    obtain ⟨x,_,hx⟩:=Finset.mem_image.mp hj
    exact ⟨x,hx⟩
  let : Nonempty {i // cycleRep1338 p i=j} := ⟨⟨hb.choose,hb.choose_spec⟩⟩
  have he : (cycleColumnMatrix1338 p u).toSquareBlock (cycleRep1338 p) j =
      cycleColumnMatrix1338 (cycleBlockPerm1338 p j)
        (fun i : {i // cycleRep1338 p i=j}=>u i.val) := by
    ext x y
    simp only [Matrix.toSquareBlock_def,cycleColumnMatrix1338]
    have h₁ : x.val=y.val ↔ x=y := Subtype.ext_iff.symm
    have h₂ : x.val=p y.val ↔ x=cycleBlockPerm1338 p j y := by
      constructor
      · intro h; exact Subtype.ext h
      · intro h; exact congrArg Subtype.val h
    simp [h₁,h₂]
  rw [he]
  apply cycle_det_one_orbit1338
  exact cycleBlock_transitive1338 p j

/-- Sign is a nonzero scalar; each actual component determinant is the
binomial with exponent equal to the sum of its original column degrees. -/
theorem cycle_component_binomial1338 {I : Type*} [Fintype I] [LinearOrder I]
    (p : Perm I) (d : I→ℕ) (c : I→ℂ) (j : I) :
    1+Equiv.Perm.sign (cycleBlockPerm1338 p j) •
          (∏ i : {i // cycleRep1338 p i=j},(C (c i.val)*X^(d i.val))) =
      1+C ((Equiv.Perm.sign (cycleBlockPerm1338 p j) : ℤ) •
          (∏ i : {i // cycleRep1338 p i=j}, c i.val))*X^
          (∑ i : {i // cycleRep1338 p i=j},d i.val) := by
  rw [Finset.prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum,Units.smul_def]
  simp [mul_assoc]

#print axioms cycle_det_factors1338
#print axioms cycle_component_binomial1338
end
end RectangularH3.EvenDivisor
