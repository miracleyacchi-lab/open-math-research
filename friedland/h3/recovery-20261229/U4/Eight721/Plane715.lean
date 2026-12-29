import Shared714
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance

/-- Every additional marked tangent has two independent common evaluations
    with the first one. The dimension drop is at most w-2 from then on. -/
theorem plane715 {a b r e n k w:ℕ} {O:Type}
    (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)
    (N:Matrix (Fin a×Fin b) (Fin e) ℂ) (M:Matrix (Fin e) (Fin r) ℂ)
    (R:Matrix (Fin e) (Fin n) ℂ) (s:Fin (k+1)↪Fin r)
    (hw:2≤w) (inj:Function.Injective N.mulVec) (lift:N*M=paperLiteralSupport1550 F)
    (full:∀z:Fin a×Fin b→ℂ,(∀i,rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) (s i) *ᵥ z=0)→z=0)
    (pair:∀i j:Fin r,j≠i→2≤finrank ℂ (pair711 u F i j))
    (same:range R.mulVecLin=paperPhysicalS2135 (fun i=>Nᵀ*paperRawArms2135 u i) M)
    (weight:∀i,(Mᵀ*(Nᵀ*paperRawArms2135 u i)).rank=w) :
    finrank ℂ (ker Rᵀ.mulVecLin)≤w+k*(w-2) := by
  classical
  let A (i:Fin r):=rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i
  let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
  let d:=finrank ℂ (ker Rᵀ.mulVecLin)
  obtain ⟨Z,ran,zInj⟩:=basis713 (ker Rᵀ.mulVecLin)
  have inc : range M.mulVecLin≤range Z.mulVecLin:=by
    rw [ran];exact paper_original_support_in_Z_p60 R T M same
  let C (i:Fin (k+1)):=ker (A (s i) * (N*Z)).mulVecLin
  have card : finrank ℂ (Fin d→ℂ)=d:=by rw [Module.finrank_pi,Fintype.card_fin]
  change d≤_
  rw [←card]
  apply drop713 C hw
  · intro i
    have h:=(paper_enlarged_owner_ker2135 M T R Z same ran inc (s i)).2.trans (weight (s i))
    have trans:(Zᵀ*T (s i))ᵀ=A (s i) * (N*Z):=by
      simp only [T,Matrix.transpose_mul,Matrix.transpose_transpose,paperRawArms2135,Matrix.mul_assoc,A]
    rw [←Matrix.rank_transpose,trans] at h
    rw [add_comm,←h]
    exact LinearMap.finrank_range_add_finrank_ker _
  · intro i ne
    rw [card]
    exact loss714 u (s 0) (s i) F N M Z inc lift (pair _ _ (fun h=>ne (s.injective h)))
  intro v hv
  have h : N *ᵥ (Z *ᵥ v)=0:=by
    apply full
    intro i
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
    exact hv i
  apply zInj
  rw [Matrix.mulVec_zero]
  apply inj
  rw [Matrix.mulVec_zero]
  exact h
#print axioms plane715
end
end RectangularH3.PaperPencil
