import SecondMarkedCompensation93
import SecondWholeMovingKernel93
import PaperPhysicalFlag89

namespace RectangularH3.SecondReserve90
open Polynomial Matrix RectangularH3.Paper
open scoped Polynomial BigOperators Matrix
variable {K : Type} [Field K] [DecidableEq K]

noncomputable def coefOfNodes93 (R : Finset K) (p q : Nat) (w : ↥R → K)
    (j : CoeffGrid91 p q) : K :=
  ∑ t : ↥R, w t * (t.val^j.1.val * t.val^j.2.val)

omit [DecidableEq K] in
theorem node_covector_coordinates93 (R : Finset K) (p q : Nat) (w : ↥R → K)
    (f : CoeffGrid91 p q → K) :
    nodeCovector93 R p q w f = ∑ j, f j * coefOfNodes93 R p q w j := by
  change (∑ t : ↥R, w t * ∑ j : CoeffGrid91 p q, f j * (_ * _)) = _
  simp only [coefOfNodes93,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun t _ => by ac_rfl

noncomputable def coeffFunctional93 {E : Type*} [Fintype E] (c : E → K) : (E → K) →ₗ[K] K where
  toFun f := ∑ j, f j * c j
  map_add' f g := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' s f := by simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply,mul_assoc]

/-- Actual scalar curve through the physical coefficient configuration.
All original marks are fixed, and the moving covector kills each literal
product at every parameter while attaining the prescribed first jet. -/
theorem physical_marked_covector93 (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r : K) (hr : r ∉ I ∪ J) (marked : Set (TruncIdx91 I J R))
    (w : ↥R → K) (t₀ : ↥R) (hw : w t₀ ≠ 0)
    (dc : CoeffGrid91 I.card J.card → K)
    (hm : ∀ i ∈ marked, ∑ j, truncCoeff91 I J R r i j * dc j = 0) :
    ∃ (V : TruncIdx91 I J R → CoeffGrid91 I.card J.card → K[X])
      (ψ : CoeffGrid91 I.card J.card → K[X]),
      (∀ i, ∃ f g df dg : K[X], V i = productArc93 I.card J.card f g df dg) ∧
      (∀ i j, (V i j).eval 0 = truncCoeff91 I J R r i j) ∧
      (∀ i ∈ marked, ∀ s : K, ∀ j, (V i j).eval s = truncCoeff91 I J R r i j) ∧
      (∀ s i, ∑ j, (V i j).eval s * (ψ j).eval s = 0) ∧
      (∀ j, (ψ j).eval 0 = coefOfNodes93 R I.card J.card w j) ∧
      (∀ j, (ψ j).derivative.eval 0 = dc j) := by
  classical
  obtain ⟨V,hprod,hV,hfixed,hcomp⟩ := actual_marked_compensation93 I J R hIJ hR r hr
    marked w t₀ hw (coeffFunctional93 dc) hm
  let W : Matrix (TruncIdx91 I J R) (CoeffGrid91 I.card J.card) K[X] := Matrix.of V
  let M := jet0Mat83 W
  have hmcol : Mᵀ.col = truncCoeff91 I J R r := by
    funext i j
    exact hV i j
  have hind : LinearIndependent K Mᵀ.col := by
    rw [hmcol]
    exact trunc_coeff_independent91 I J R hIJ r hr
  obtain ⟨e,he⟩ := choose_physical_rows89 Mᵀ hind
  have he' : (M.submatrix id e).det ≠ 0 := by
    have hEq : Mᵀ.submatrix e id = (M.submatrix id e)ᵀ := rfl
    rwa [hEq,Matrix.det_transpose] at he
  have hz (i : TruncIdx91 I J R) :
      ∑ j, (W i j).eval 0 * coefOfNodes93 R I.card J.card w j = 0 := by
    simp only [show ∀ i j, (W i j).eval 0 = truncCoeff91 I J R r i j from hV]
    rw [← node_covector_coordinates93]
    change (∑ t : ↥R, w t * evalGrid91 t.val t.val (truncCoeff91 I J R r i)) = 0
    apply Finset.sum_eq_zero
    intro t _
    have ht := congrArg (fun f : ↥R → K => f t)
      (truncKernelRow91 I J R hIJ hR r hr i).property
    change evalGrid91 t.val t.val (truncCoeff91 I J R r i) = 0 at ht
    rw [ht,mul_zero]
  have hd (i : TruncIdx91 I J R) :
      ∑ j, ((W i j).derivative.eval 0 * coefOfNodes93 R I.card J.card w j +
        (W i j).eval 0 * dc j) = 0 := by
    rw [Finset.sum_add_distrib,← node_covector_coordinates93]
    simp only [show ∀ i j, (W i j).eval 0 = truncCoeff91 I J R r i j from hV]
    exact hcomp i
  obtain ⟨ψ,ha,hψ0,hψ1⟩ := moving_original_rows93 W e he'
    (coefOfNodes93 R I.card J.card w) dc hz hd
  exact ⟨V,ψ,hprod,hV,hfixed,ha,hψ0,hψ1⟩

#print axioms physical_marked_covector93
end RectangularH3.SecondReserve90
