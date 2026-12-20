import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.FirstAxes.SixOne

open scoped BigOperators Matrix
open Matrix

/-- This is the literal restriction used in §2, not the implication
'dimension ≥' for already-fixed quotient maps. -/
theorem owner_onto_of_stacked_onto {F V U W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W]
    (P : V →ₗ[F] U) (Q : V →ₗ[F] W)
    (h : Function.Surjective (P.prod Q)) :
    Function.Surjective (Q.domRestrict (LinearMap.ker P)) := by
  intro w
  obtain ⟨v,hv⟩ := h (0,w)
  exact ⟨⟨v,LinearMap.mem_ker.mpr (congrArg Prod.fst hv)⟩,congrArg Prod.snd hv⟩

/-- One common parameter per entry of every labeled receiver map. The
ordered pair uses a square minor with disjoint literal row indices and
distinct coordinate columns. -/
noncomputable def ownerPairMinor {F R B I : Type*} [Field F]
    (rows : I ↪ R) (cols : I ↪ B) :
    Matrix I I (MvPolynomial (R×B) F) :=
  Matrix.of fun i j => MvPolynomial.X (rows i, cols j)

theorem ownerPairMinor_det_ne_zero {F R B I : Type*} [Field F]
    [Fintype I] [DecidableEq I] (rows : I ↪ R) (cols : I ↪ B) :
    (ownerPairMinor (F:=F) rows cols).det ≠ 0 := by
  classical
  let x (p : R×B) : F := if ∃ i : I, (rows i,cols i) = p then 1 else 0
  have hmatrix : (ownerPairMinor (F:=F) rows cols).map (MvPolynomial.eval x) = 1 := by
    ext i j
    have hpair : (∃ k : I, (rows k, cols k) = (rows i,cols j)) ↔ i=j := by
      constructor
      · rintro ⟨k,h⟩
        exact (rows.injective (congrArg Prod.fst h)).symm.trans
          (cols.injective (congrArg Prod.snd h))
      · rintro rfl
        exact ⟨i,rfl⟩
    simp [ownerPairMinor, x, Matrix.one_apply]
  intro h
  have he := congrArg (MvPolynomial.eval x) h
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hmatrix, Matrix.det_one, map_zero] at he
  exact one_ne_zero he

/-- The entry parameters are shared across all owner/receiver pairs; only
the witness specializations used to prove each polynomial nonzero may differ. -/
theorem ownerPairs_common_nonzero {F R B G : Type*} [Field F] [Infinite F]
    [Fintype G] {I : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (rows : ∀ g, I g ↪ R) (cols : ∀ g, I g ↪ B)
    (D : MvPolynomial (R×B) F) (hD : D ≠ 0) :
    ∃ x : R×B → F, MvPolynomial.eval x D ≠ 0 ∧
      ∀ g, ((ownerPairMinor (F:=F) (rows g) (cols g)).map (MvPolynomial.eval x)).det ≠ 0 := by
  classical
  let P (g : G) := (ownerPairMinor (F:=F) (rows g) (cols g)).det
  have hp (g : G) : P g ≠ 0 := ownerPairMinor_det_ne_zero (rows g) (cols g)
  have hprod : D * ∏ g, P g ≠ 0 := mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun g _ => hp g)
  have hx : ∃ x : R×B → F, MvPolynomial.eval x (D*∏ g,P g) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext fun x => by rw [h,map_zero])
  obtain ⟨x,hx⟩ := hx
  rw [map_mul,map_prod] at hx
  obtain ⟨hD', hP'⟩ := mul_ne_zero_iff.mp hx
  refine ⟨x,hD',fun g => ?_⟩
  have h := Finset.prod_ne_zero_iff.mp hP' g (Finset.mem_univ g)
  dsimp only [P] at h
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at h
  exact h

#print axioms owner_onto_of_stacked_onto
#print axioms ownerPairMinor_det_ne_zero
#print axioms ownerPairs_common_nonzero
end RectangularH3.FirstAxes.SixOne
