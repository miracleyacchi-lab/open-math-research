import PaperRawPairKernelProbes1716
import PaperGammaConsistency1405

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap MvPolynomial RectangularH3.SharedSpine
noncomputable section

variable {O : Type} [Fintype O] {a b r : ℕ}

def paperRawPairK1716 (u : PaperRawPairVars1716 a b r O→ℂ) (i : Fin r) :
    Submodule ℂ (Fin a×Fin b→ℂ) :=
  LinearMap.ker (rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i).mulVecLin

def paperRawChangeGamma1716 (u : PaperRawPairVars1716 a b r O→ℂ) (G : Matrix O (Fin r) ℂ) :
    PaperRawPairVars1716 a b r O→ℂ :=
  Sum.elim (u ∘ Sum.inl) (fun t=>G t.1 t.2)

/-- Maximal rank of the *entire* literal system for fixed original pair
coordinates implies maximal rank of Gamma restricted to the actual
physical K_i.  This uses the exact kernel equivalence, not a
maximal-rank assertion on independent formal K_i. -/
theorem paper_raw_gamma_rank_read1716 (u : PaperRawPairVars1716 a b r O→ℂ)
    (G : Matrix O (Fin r) ℂ) :
    let K := paperRawPairK1716 u
    ((paperRawKernelPoly1716 a b r O).map (eval (paperRawChangeGamma1716 u G))).rank+
      finrank ℂ (LinearMap.ker (paperGammaMap1405 K G))=Fintype.card (PaperRawFVars1716 a b r) := by
  classical
  dsimp only
  let K := paperRawPairK1716 u
  have hM : (paperRawKernelPoly1716 a b r O).map (eval (paperRawChangeGamma1716 u G))=
      paperLiteralGamma1550 (paperRawX1716 u) (paperRawY1716 u) G := by
    rw [paperRawKernelPoly_eval1716]
    rfl
  have hEq := (Classical.choice
    (paperLiteralGamma_kernel_equiv1550 (paperRawX1716 u) (paperRawY1716 u) G)).finrank_eq
  change finrank ℂ (LinearMap.ker (paperLiteralGamma1550 (paperRawX1716 u) (paperRawY1716 u) G).mulVecLin)=
    finrank ℂ (LinearMap.ker (paperGammaMap1405 K G)) at hEq
  have hDim := LinearMap.finrank_range_add_finrank_ker
    (paperLiteralGamma1550 (paperRawX1716 u) (paperRawY1716 u) G).mulVecLin
  rw [Module.finrank_pi] at hDim
  rw [hM,←hEq]
  exact hDim

theorem paper_raw_gamma_rank_compare1716 (u : PaperRawPairVars1716 a b r O→ℂ)
    (G₁ G₂ : Matrix O (Fin r) ℂ) :
    let K := paperRawPairK1716 u
    ((paperRawKernelPoly1716 a b r O).map (eval (paperRawChangeGamma1716 u G₁))).rank≤
      ((paperRawKernelPoly1716 a b r O).map (eval (paperRawChangeGamma1716 u G₂))).rank ↔
      finrank ℂ (LinearMap.range (paperGammaMap1405 K G₁))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K G₂)) := by
  dsimp only
  let K := paperRawPairK1716 u
  have h₁ := paper_raw_gamma_rank_read1716 u G₁
  have h₂ := paper_raw_gamma_rank_read1716 u G₂
  have hD₁ := LinearMap.finrank_range_add_finrank_ker (paperGammaMap1405 K G₁)
  have hD₂ := LinearMap.finrank_range_add_finrank_ker (paperGammaMap1405 K G₂)
  dsimp only [K] at hD₁ hD₂
  dsimp only at h₁ h₂
  omega

/-- Literal F coordinate columns are the actual original vectors in K_i.
The support matrix is the original linearCombination map after this
literal identification. -/
def paperRawFRead1716 (u : PaperRawPairVars1716 a b r O→ℂ)
    (F : PaperRawFVars1716 a b r→ℂ)
    (hF : ((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0) :
    ∀i,paperRawPairK1716 u i :=
  fun i=>⟨fun t=>F (i,t),by
    rw [paperRawKernelPoly_eval1716] at hF
    exact ((paperLiteralGamma_mulVec1550 _ _ _ _).mp hF).1 i⟩

omit [Fintype O] in
theorem paperRawFRead_gamma_zero1716 (u : PaperRawPairVars1716 a b r O→ℂ)
    (F : PaperRawFVars1716 a b r→ℂ)
    (hF : ((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0) :
    paperGammaMap1405 (paperRawPairK1716 u) (paperRawGamma1716 u) (paperRawFRead1716 u F hF)=0 := by
  have hh := hF
  rw [paperRawKernelPoly_eval1716] at hh
  have h := ((paperLiteralGamma_mulVec1550 _ _ _ _).mp hh).2
  funext o t
  change (∑i,paperRawGamma1716 u o i • (paperRawFRead1716 u F hF i).val) t=0
  simpa [Finset.sum_apply,paperRawFRead1716] using h o t

omit [Fintype O] in
theorem paperRawFRead_support1716 (u : PaperRawPairVars1716 a b r O→ℂ)
    (F : PaperRawFVars1716 a b r→ℂ)
    (hF : ((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0) :
    paperSupport1405 (paperRawPairK1716 u) (paperRawFRead1716 u F hF)=
      (paperLiteralSupport1550 F).mulVecLin := by
  apply LinearMap.ext
  intro v
  funext t
  simp [paperSupport1405,Fintype.linearCombination_apply,Finset.sum_apply,
    paperRawFRead1716,paperLiteralSupport1550,Matrix.mulVec,dotProduct,mul_comm]

omit [Fintype O] in
/-- Conversely an actual Gamma kernel vector gives the literal original
all-pair matrix solution. This is needed to transport max support and
min intersection bounds to other Gamma choices on the same raw point. -/
theorem paperRawFWrite1716 (u : PaperRawPairVars1716 a b r O→ℂ)
    (G : Matrix O (Fin r) ℂ) (F : ∀i,paperRawPairK1716 u i)
    (hF : paperGammaMap1405 (paperRawPairK1716 u) G F=0) :
    let v : PaperRawFVars1716 a b r→ℂ := fun t=>(F t.1).val t.2
    ((paperRawKernelPoly1716 a b r O).map (eval (paperRawChangeGamma1716 u G)))*ᵥv=0 ∧
      paperSupport1405 (paperRawPairK1716 u) F=(paperLiteralSupport1550 v).mulVecLin := by
  dsimp only
  constructor
  · rw [paperRawKernelPoly_eval1716]
    change paperLiteralGamma1550 (paperRawX1716 u) (paperRawY1716 u) G*ᵥ
        (fun t=>(F t.1).val t.2)=0
    apply (paperLiteralGamma_mulVec1550 _ _ _ _).mpr
    refine ⟨fun i=>(F i).property,?_⟩
    intro o t
    have he := congrFun (congrFun hF o) t
    simpa [paperGammaMap1405,Finset.sum_apply] using he
  · apply LinearMap.ext
    intro v
    funext t
    simp [paperSupport1405,Fintype.linearCombination_apply,Finset.sum_apply,
      paperLiteralSupport1550,Matrix.mulVec,dotProduct,mul_comm]

#print axioms paper_raw_gamma_rank_read1716
#print axioms paper_raw_gamma_rank_compare1716
#print axioms paperRawFRead_gamma_zero1716
#print axioms paperRawFRead_support1716
#print axioms paperRawFWrite1716
end
end RectangularH3.PaperPencil
