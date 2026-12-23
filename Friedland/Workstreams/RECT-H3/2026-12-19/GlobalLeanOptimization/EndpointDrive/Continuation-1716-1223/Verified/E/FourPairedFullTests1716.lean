import FourPairedSideData1716
import FourPairedFactorTests1630
import FourPairedProduct1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

/-- All the simultaneous left-kernel tests, indexed by the original
factor positions, suffice for the actual L*B*R polynomial image.
The repeated roots are tested by both physical covectors. -/
theorem paired_full_factor_tests1716 {l q v δ:ℕ} (hv:v≤l) (hδ:δ≤l)
    (B:Matrix (Fin l) (Fin l) ℂ[X]) (tB:Fin l→ℂ) (hiB:Function.Injective tB)
    (γ:ℂ) (hγ:γ≠0) (hDet:B.det=C γ*(∏i,(X-C (tB i))))
    (ζB:Fin l→Fin l→ℂ)
    (hBI:∀i y,(∃x,(B.map (evalRingHom (tB i))).mulVec x=y)↔dotProduct (ζB i) y=0)
    (D:PairedSideData1716 (q:=q) hv hδ B tB)
    (f:Fin l→ℂ[X])
    (hTest:∀a:PairedFactorSlot1716 l q v,
      dotProduct (pairedAllCov1716 hv B D.u tB ζB a)
        (fun j=>(f j).eval (Sum.elim D.u tB a))=0):
    ∃g:Fin l→ℂ[X],(pairedLeftFactor1716 D.u*B*pairedRightFactor1716 hv D.u).mulVec g=f := by
  classical
  let tL:=pairedLeftRoots1716 D.u
  let tR:=pairedRightRoots1716 hv D.u
  let αL:=pairedDiagNormalize1550 tL
  let αR:=pairedDiagNormalize1550 tR
  have hL0:∀j i,tL j i≠0:=fun j i=>D.neZero (Sum.inl (j,i))
  have hR0:∀j i,tR j i≠0:=fun j i=>D.neZero (Sum.inr (pairedWEquiv1716 hv ⟨j,i⟩))
  have hαL:∀j,αL j≠0:=fun j=>(paired_diag_normalize1550 tL hL0 j).1
  have hαR:∀j,αR j≠0:=fun j=>(paired_diag_normalize1550 tR hR0 j).1
  have hLB:∀j i s,tB s≠tL j i:=fun j i s=>(D.sepB (Sum.inl (j,i)) s).symm
  have hLR:∀j i a s,tR a s≠tL j i:=fun j i a s=>(D.sepLR (j,i) (pairedWEquiv1716 hv ⟨a,s⟩)).symm
  have hBR:∀j i s,tR j i≠tB s:=fun j i s=>D.sepB (Sum.inr (pairedWEquiv1716 hv ⟨j,i⟩)) s
  apply paired_product_image1550 tL tR αL αR D.injL D.injR hαL hαR B
    tB hiB γ hγ hDet hLB hLR hBR
  · intro j i
    apply (paired_product_left_eval1630 tL tR αL αR B hαL hαR (tL j i)
      (paired_central_eval_nonzero1716 B tB γ hγ hDet _ (fun s=>(hLB j i s).symm))
      (fun a r=>(hLR j i a r).symm) _).mpr
    intro a ha
    obtain ⟨s,hs⟩:=ha
    rw [hs]
    have h:=hTest (Sum.inl (Sum.inl (a,s)))
    change dotProduct (Pi.single a (1:ℂ)) (fun j=>(f j).eval (tL a s))=0 at h
    simpa [single_dotProduct] using h
  · intro i
    apply (paired_product_middle_eval1630 tL tR αL αR B hαL hαR (tB i)
      (fun j s=>hLB j s i) (fun j s=>(hBR j s i).symm) (ζB i) _ (hBI i)).mpr
    exact hTest (Sum.inr i)
  · intro j i
    apply (paired_product_right_eval1630 tL tR αL αR B hαL hαR (tR j i)
      (fun a s=>hLR a s j i) (paired_central_eval_nonzero1716 B tB γ hγ hDet _ (hBR j i)) _).mpr
    intro a ha
    obtain ⟨s,hs⟩:=ha
    rw [hs]
    let z:=pairedWEquiv1716 hv ⟨a,s⟩
    have h:=hTest (Sum.inl (Sum.inr z))
    have hz:a=pairedTailIndex1550 hv z:=paired_W_coord1716 hv ⟨a,s⟩
    change dotProduct
      (fun x=>(((pairedDiag1550 tL αL*B).map (evalRingHom (tR a s))).adjugate)
        (pairedTailIndex1550 hv z) x) (fun j=>(f j).eval (tR a s))=0 at h
    rwa [←hz] at h

#print axioms paired_full_factor_tests1716
end
end RectangularH3.Four.V24
