import FourPairedFullTests1716
import FourPairedCovNonzero1716
import FourPairedProductChain1630
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

/-- §6.18–20 exact original ordinary and extra labels, with the SAME
selected slopes and all interval covectors.  Every ordinary/cross test
on the original labels is used, including the separate extra test at
its paired donor; the final δ tests are induced by the same covectors. -/
theorem paired_original_interval_chain1716 {l q v k J δ:ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hδ:0<δ) (hδl:δ<l) (hδm:δ≤q*l+v) (hEq:k*l=J*(q*l+v)+δ)
    (π:Equiv.Perm (Fin l)) (hπ:∀j,(π j).val=(j.val+v)%l)
    (β:Fin l→ℂ) (hβ:∀j,β j≠0)
    (tB:Fin l→ℂ) (hiB:Function.Injective tB) (htB:∀i,tB i≠0)
    (γ:ℂ) (hγ:γ≠0)
    (hDet:(cyclicPolyMatrix1338 π β (fun _=>1)).det=C γ*(∏i,(X-C (tB i))))
    (ζB:Fin l→Fin l→ℂ) (hζB:∀i,ζB i≠0)
    (hBI:∀i y,(∃x,((cyclicPolyMatrix1338 π β (fun _=>1)).map (evalRingHom (tB i))).mulVec x=y)
      ↔dotProduct (ζB i) y=0)
    (D:PairedSideData1716 (q:=q) hvl.le hδl.le (cyclicPolyMatrix1338 π β (fun _=>1)) tB):
    ∃ (t:Fin (q*l+v-δ)→ℂ) (sel:Fin δ↪Fin (q*l+v-δ))
      (ζ:Fin (q*l+v-δ)→Fin l→ℂ) (ξ:Fin δ→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧ (∀s,ξ s≠0) ∧
      Function.Injective (Matrix.of (fun i j=>ξ i (pairedTailIndex1550 hδl.le j))).mulVec ∧
      ∀ X₀:ℕ→Fin l→ℂ,
        (∀i,i<J→∀j,dotProduct (ζ j)
          (fun x=>(intervalPoly1338 X₀ ((i*(q*l+v))/l)
            (intervalWidth1338 l (i*(q*l+v)) ((i+1)*(q*l+v))) x).eval (t j))=0) →
        (∀i,i<J→∀s,dotProduct (ξ s)
          (fun x=>(intervalPoly1338 X₀ ((i*(q*l+v))/l)
            (intervalWidth1338 l (i*(q*l+v)) ((i+1)*(q*l+v))) x).eval (t (sel s)))=0) →
        (∀s,dotProduct (ξ s) (X₀ (k-1))=0) →
        ∀r,r<k→∀x,X₀ r x=0 := by
  classical
  let B:=cyclicPolyMatrix1338 π β (fun _=>1)
  let cov:=pairedAllCov1716 hvl.le B D.u tB ζB
  obtain ⟨e,sel,t,hi,hJRead,hKRead,hRead⟩:=paired_factor_roster1716 hq hδm D.J D.K D.dis
    D.u tB hiB D.only D.repeated D.sepB
  let ζ : Fin (q*l+v-δ)→Fin l→ℂ:=fun j=>cov (e.symm (Fin.castAdd δ j))
  let ξ : Fin δ→Fin l→ℂ:=fun j=>cov (e.symm (Fin.natAdd (q*l+v-δ) j))
  have hzAll:∀a,cov a≠0:=paired_all_cov_nonzero1716 hvl.le hδl.le B tB γ hγ hDet ζB hζB D
  have ht:∀i,t i≠0:=by
    intro i
    let a:=e.symm (Fin.castAdd δ i)
    have ha:=hRead a
    have he:e a=Fin.castAdd δ i:=e.apply_symm_apply _
    rw [he] at ha
    change Sum.elim D.u tB a=t (pairedIndex1520 sel (Fin.castAdd δ i)) at ha
    simp only [pairedIndex1520,Fin.addCases_left,id_eq] at ha
    rw [←ha]
    cases a with
    | inl a=>exact D.neZero a
    | inr a=>exact htB a
  have hξ:∀s,ξ s=pairedSideCov1716 hvl.le B D.u (D.J s):=by
    intro s
    unfold ξ
    rw [←hJRead s,e.symm_apply_apply]
    rfl
  have hTail:Function.Injective (Matrix.of (fun i j=>ξ i (pairedTailIndex1550 hδl.le j))).mulVec:=by
    simp only [hξ]
    exact D.tail
  refine ⟨t,sel,ζ,ξ,hi,ht,(fun j=>hzAll _),(fun s=>hzAll _),hTail,?_⟩
  intro X₀ htOrd htExtra hFinal
  let tL:=pairedLeftRoots1716 D.u
  let tR:=pairedRightRoots1716 hvl.le D.u
  let αL:=pairedDiagNormalize1550 tL
  let αR:=pairedDiagNormalize1550 tR
  let M:=pairedLeftFactor1716 D.u*B*pairedRightFactor1716 hvl.le D.u
  let b:=fun j=>αL (π j)*β j*αR j
  have hL0:∀j i,tL j i≠0:=fun j i=>D.neZero (Sum.inl (j,i))
  have hR0:∀j i,tR j i≠0:=fun j i=>D.neZero (Sum.inr (pairedWEquiv1716 hvl.le ⟨j,i⟩))
  obtain ⟨hb,hDeg,hLead,h0⟩:=paired_product_leading1550 hq π β hβ tL tR hL0 hR0
  apply paired_chain_tail_zero1550 hl hq hv hvl hJ hδ hδl hEq π hπ b hb M hDeg hLead h0 X₀ ?_ ξ hTail hFinal
  intro i hiJ
  apply paired_full_factor_tests1716 hvl.le hδl.le B tB hiB γ hγ hDet ζB hBI D
  intro a
  have hEval:=hRead a
  let j:=e a
  have hj:e.symm j=a:=e.symm_apply_apply a
  change Sum.elim D.u tB a=t (pairedIndex1520 sel j) at hEval
  rw [hEval,←hj]
  induction j using Fin.addCases with
  | left j=>
    simp only [pairedIndex1520,Fin.addCases_left,id_eq]
    exact htOrd i hiJ j
  | right j=>
    simp only [pairedIndex1520,Fin.addCases_right]
    exact htExtra i hiJ j

#print axioms paired_original_interval_chain1716
end
end RectangularH3.Four.V24
