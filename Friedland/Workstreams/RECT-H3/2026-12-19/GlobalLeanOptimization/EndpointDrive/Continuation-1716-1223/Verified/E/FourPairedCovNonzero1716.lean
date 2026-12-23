import FourPairedSideData1716
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

private theorem paired_vec_inverse_ne_zero1716 {l:ℕ} (A:Matrix (Fin l) (Fin l) ℂ)
    (hA:A.det≠0) (z:Fin l→ℂ) (hz:z≠0) : z ᵥ* A⁻¹≠0 := by
  intro h
  apply hz
  have he:=congrArg (fun v:Fin l→ℂ=>v ᵥ* A) h
  rw [vecMul_vecMul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.vecMul_one,Matrix.zero_vecMul] at he
  exact he

private theorem paired_adjugate_row_ne_zero1716 {l:ℕ} (A:Matrix (Fin l) (Fin l) ℂ)
    (hA:A.det≠0) (j:Fin l) : (fun i=>A.adjugate j i)≠0 := by
  intro h
  have h' : dotProduct (fun i=>A.adjugate j i) (A.mulVec (Pi.single j 1))=0:=by rw [h];simp
  have hz:dotProduct (fun i=>A⁻¹ j i) (A.mulVec (Pi.single j 1))=0:=
    (paired_adjugate_test1630 A hA j _).mp h'
  have he := congrFun (show A⁻¹.mulVec (A.mulVec (Pi.single j 1))=Pi.single j 1 by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]) j
  change dotProduct (fun i=>A⁻¹ j i) (A.mulVec (Pi.single j 1))=((Pi.single j (1:ℂ) : Fin l→ℂ) j) at he
  simp only [Pi.single_eq_same] at he
  rw [hz] at he
  exact zero_ne_one he

theorem paired_all_cov_nonzero1716 {l q v δ:ℕ} (hv:v≤l) (hδ:δ≤l)
    (B:Matrix (Fin l) (Fin l) ℂ[X]) (tB:Fin l→ℂ)
    (γ:ℂ) (hγ:γ≠0) (hDet:B.det=C γ*(∏i,(X-C (tB i))))
    (ζB:Fin l→Fin l→ℂ) (hζB:∀i,ζB i≠0)
    (D:PairedSideData1716 (q:=q) hv hδ B tB)
    (a:PairedFactorSlot1716 l q v) : pairedAllCov1716 hv B D.u tB ζB a≠0 := by
  classical
  let tL:=pairedLeftRoots1716 D.u
  let αL:=pairedDiagNormalize1550 tL
  have hαL:∀j,αL j≠0:=fun j=>(paired_diag_normalize1550 tL (fun j i=>D.neZero (Sum.inl (j,i))) j).1
  cases a with
  | inl a=>
    cases a with
    | inl a=>
      change (Pi.single a.1 (1:ℂ):Fin l→ℂ)≠0
      intro h
      have h':=(congrFun h a.1)
      simp at h'
    | inr i=>
      apply paired_adjugate_row_ne_zero1716
      change ((pairedDiag1550 tL αL*B).map (evalRingHom (D.u (Sum.inr i)))).det≠0
      rw [Matrix.map_mul,Matrix.det_mul]
      exact mul_ne_zero
        (paired_diag_eval_det1630 tL αL hαL _ (fun a j=>(D.sepLR (a,j) i).symm))
        (paired_central_eval_nonzero1716 B tB γ hγ hDet _ (D.sepB (Sum.inr i)))
  | inr i=>
    apply paired_vec_inverse_ne_zero1716
    · exact paired_diag_eval_det1630 tL αL hαL _ (fun j s=>(D.sepB (Sum.inl (j,s)) i).symm)
    · exact hζB i

#print axioms paired_all_cov_nonzero1716
end
end RectangularH3.Four.V24
