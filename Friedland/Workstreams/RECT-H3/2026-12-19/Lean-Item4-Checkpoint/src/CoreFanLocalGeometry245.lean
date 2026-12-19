import CoreFanGlobalGeometry244
import CoreFanOrderedFrame220

/-! The actual product matrix is the transpose of the original radial
family, and the transpose of the certified frame is its quotient map. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Module Submodule
open scoped BigOperators
noncomputable section
variable {S : Type*}
variable {n q R : S → ℕ} {p : ℕ}

def coreFlatten245 (p n : ℕ) : (Fin p → Fin n → ℂ) ≃ₗ[ℂ] (Fin p × Fin n → ℂ) where
  toFun f z := f z.1 z.2
  invFun f i j := f (i,j)
  left_inv := by intro f; rfl
  right_inv := by intro f; rfl
  map_add' := by intro f g; rfl
  map_smul' := by intro c f; rfl

def coreLocalMarks245 (D : Blocks149 n q R p) (g : S) :
    Matrix (Fin (R g)) (Fin p × Fin (n g)) ℂ :=
  fun l ij => blockRadial149 D g l ij.1 ij.2

theorem core_local_exact245 (D : Blocks149 n q R p) (g : S)
    (hD : R g + q g = p*n g)
    (hM : Function.Surjective (coreLocalMarks245 D g).mulVec)
    (hF : Function.Injective (orderedFrame220 D g).mulVec)
    (hK : (orderedFrame220 D g).mulVecLin.range = (coreLocalMarks245 D g).mulVecLin.ker) :
    LinearIndependent ℂ (blockRadial149 D g) ∧
      LinearMap.ker (coreLocalQuotient244 D g) =
        Submodule.span ℂ (Set.range (blockRadial149 D g)) ∧
      Function.Surjective (coreLocalQuotient244 D g) := by
  classical
  let M := coreLocalMarks245 D g
  let F := orderedFrame220 D g
  let f := coreFlatten245 p (n g)
  let Q := coreLocalQuotient244 D g
  have hQT : Q = Fᵀ.mulVecLin.comp f.toLinearMap := by
    apply LinearMap.ext
    intro u
    funext d
    change (∑ i,∑ j, u i j * D.F g i j d)=
      ∑ ij : Fin p × Fin (n g), D.F g ij.1 ij.2 d * u ij.1 ij.2
    rw [Fintype.sum_prod_type]
    simp only [mul_comm]
  have hR' : LinearIndependent ℂ (fun l => M.row l) :=
    Matrix.mulVec_injective_iff.mp
      ((Contact.mulVec_injective_iff_transpose_surjective Mᵀ).2
        (by simpa only [Matrix.transpose_transpose] using hM))
  have hR : LinearIndependent ℂ (blockRadial149 D g) :=
    hR'.map' f.symm.toLinearMap (LinearMap.ker_eq_bot.mpr f.symm.injective)
  have hSur : Function.Surjective Q := by
    rw [hQT]
    exact ((Contact.mulVec_injective_iff_transpose_surjective F).1 hF).comp f.surjective
  have hSub : span ℂ (Set.range (blockRadial149 D g)) ≤ LinearMap.ker Q := by
    apply span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext d
    have hcol : F.col d ∈ LinearMap.ker M.mulVecLin := by
      rw [← hK]
      refine ⟨Pi.single d 1,?_⟩
      change F.mulVec (Pi.single d 1) = _
      exact Matrix.mulVec_single_one F d
    have hz := congrFun (LinearMap.mem_ker.mp hcol) l
    change ∑ ij : Fin p × Fin (n g), blockRadial149 D g l ij.1 ij.2 * D.F g ij.1 ij.2 d = 0 at hz
    rw [Fintype.sum_prod_type] at hz
    exact hz
  refine ⟨hR,(Submodule.eq_of_le_of_finrank_le hSub ?_).symm,hSur⟩
  rw [finrank_span_eq_card hR,Fintype.card_fin]
  have hd := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSur,finrank_top] at hd
  change _ + _ = finrank ℂ (Fin p → Fin (n g) → ℂ) at hd
  have hN : finrank ℂ (Fin p → Fin (n g) → ℂ) = p*n g := by
    rw [f.finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [hN] at hd
  simp at hd
  omega

#print axioms core_local_exact245
end
end RectangularH3.FortyEight.SmallWide
