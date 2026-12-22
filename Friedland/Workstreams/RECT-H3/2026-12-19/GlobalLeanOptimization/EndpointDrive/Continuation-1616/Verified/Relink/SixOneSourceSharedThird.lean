import SixOneRawEvenWeights
import Mathlib.Algebra.MvPolynomial.Rename
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {G B L C R T : Type*} [Fintype C] [DecidableEq C]

abbrev SourceSharedVar (G B L C : Type*) :=
  (G × B × B) ⊕ ((L × C) ⊕ (G × C × C))

def sourceSharedThirdFrame (g : G) (e : C ≃ R ⊕ T) (rem : R → L) :
    Matrix C C (MvPolynomial (SourceSharedVar G B L C) ℂ) :=
  Matrix.of fun i j => (e j).elim
    (fun r => X (Sum.inr (Sum.inl (rem r,i))))
    (fun _ => X (Sum.inr (Sum.inr (g,i,j))))

def sourceSharedThirdNumerator (g : G) (e : C ≃ R ⊕ T) (rem : R → L)
    (l : L) (t : T) : MvPolynomial (SourceSharedVar G B L C) ℂ :=
  ((sourceSharedThirdFrame (B:=B) g e rem).adjugate.mulVec
    (fun i => X (Sum.inr (Sum.inl (l,i))))) (e.symm (Sum.inr t))

theorem sourceSharedThirdNumerator_readback (g : G) (e : C ≃ R ⊕ T) (rem : R → L)
    (p : SourceSharedVar G B L C → ℂ) (l : L) (t : T)
    (h : eval p (sourceSharedThirdFrame (B:=B) g e rem).det ≠ 0) :
    eval p (sourceSharedThirdNumerator (B:=B) g e rem l t) =
      eval p (sourceSharedThirdFrame (B:=B) g e rem).det *
      ((((sourceSharedThirdFrame (B:=B) g e rem).map (eval p))⁻¹).mulVec
        (fun i => p (Sum.inr (Sum.inl (l,i))))) (e.symm (Sum.inr t)) := by
  classical
  let F := sourceSharedThirdFrame (B:=B) g e rem
  have ha : F.adjugate.map (eval p) = (F.map (eval p)).adjugate :=
    (eval p).map_adjugate _
  have hd : eval p F.det = (F.map (eval p)).det := (eval p).map_det _
  have hi : F.adjugate.map (eval p) = eval p F.det • (F.map (eval p))⁻¹ := by
    rw [ha, Matrix.inv_def, Ring.inverse_eq_inv, ← hd, smul_smul, mul_inv_cancel₀ h, one_smul]
  change eval p ((F.adjugate.mulVec (fun i => X (Sum.inr (Sum.inl (l,i))))) (e.symm (Sum.inr t))) = _
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,eval_X]
  have hk (j : C) :
      eval p (F.adjugate (e.symm (Sum.inr t)) j) =
        eval p F.det * (((F.map (eval p))⁻¹) (e.symm (Sum.inr t)) j) :=
    congrFun (congrFun hi _) j
  change (∑ j, eval p (F.adjugate (e.symm (Sum.inr t)) j) *
    p (Sum.inr (Sum.inl (l,j)))) = eval p F.det * _
  simp only [hk, Finset.mul_sum, mul_assoc, F]
end
end RectangularH3.FirstAxes.SixOne
