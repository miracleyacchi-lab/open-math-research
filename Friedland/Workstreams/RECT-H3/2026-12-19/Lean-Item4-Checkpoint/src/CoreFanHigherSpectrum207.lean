import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Separable

/-! In HIGHER §3 it suffices to prove a single Bézout identity for
each actual endpoint difference. The eigenvectors then form a basis
of the whole row, not just a list of separate eigenvectors. -/
namespace RectangularH3.FortyEight.SmallWide
open Module Polynomial

theorem higherEigenbasisOfBezout207 {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Module.End K V) (u v : Polynomial K)
    (hs : Polynomial.Splits (A.charpoly.map (algebraMap K K)))
    (h : u * A.charpoly + v * A.charpoly.derivative = 1) :
    ∃ b : Basis (A.charpoly.rootSet K) K V,
      ∀ i, A (b i) = (i : K) • b i := by
  classical
  have hsep : A.charpoly.Separable := (Polynomial.separable_def' _).2 ⟨u,v,h⟩
  have hcard : Fintype.card (A.charpoly.rootSet K) = finrank K V :=
    (Polynomial.card_rootSet_eq_natDegree hsep hs).trans A.charpoly_natDegree
  have hev (i : A.charpoly.rootSet K) : A.HasEigenvalue (i : K) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly A i).2
    have hi := Polynomial.aeval_eq_zero_of_mem_rootSet i.property
    exact hi
  choose vec hv using fun i => (hev i).exists_hasEigenvector
  have hi := A.eigenvectors_linearIndependent' (fun i : A.charpoly.rootSet K => (i : K))
    Subtype.val_injective vec hv
  let b := basisOfLinearIndependentOfCardEqFinrank' vec hi hcard
  refine ⟨b, fun i => ?_⟩
  have hb : b i = vec i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' vec hi hcard) i
  rw [hb]
  exact (hv i).apply_eq_smul

#print axioms higherEigenbasisOfBezout207
end RectangularH3.FortyEight.SmallWide
