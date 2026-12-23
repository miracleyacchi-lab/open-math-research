import PaperRawPairKernelMax1716
import PaperRawLiteralKernelRead1716

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap MvPolynomial RectangularH3.SharedSpine
noncomputable section

variable {O : Type} [Fintype O] {a b r : ℕ}

omit [Fintype O] in
theorem paperRawChangeGamma_same1716 (u : PaperRawPairVars1716 a b r O→ℂ) :
    paperRawChangeGamma1716 u (paperRawGamma1716 u)=u := by
  funext t
  cases t <;> rfl

/-- The common maximum/minimum rank point of the genuine original
pair/Gamma kernel family supplies the exact fixed-raw assumptions
of native lambda reach and the *same-layer* minimum intersections.
The ambient coordinates here are the uncompressed pair coordinates;
the passage to an E-dimensional radial dual frame is separate. -/
theorem paper_raw_max_native_contact1716 (mu : ℕ) (hr : 0<r)
    (hMax : ∀ u : PaperRawPairVars1716 a b r O→ℂ,
      ((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (q : MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ)
    (hHit : paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q) :
    ∃ p g : ℕ, ∃ (u : PaperRawPairVars1716 a b r O→ℂ)
      (F : ∀i,paperRawPairK1716 u i) (P : Submodule ℂ (Fin a×Fin b→ℂ)),
      eval (Sum.elim u (fun t=>(F t.1).val t.2)) q≠0 ∧
      LinearMap.range (paperSupport1405 (paperRawPairK1716 u) F)=P ∧
      paperGammaMap1405 (paperRawPairK1716 u) (paperRawGamma1716 u) F=0 ∧
      finrank ℂ P=p ∧ (∀i,finrank ℂ ((paperRawPairK1716 u i)⊓P : Submodule ℂ (Fin a×Fin b→ℂ))=g) ∧
      (∀ G : Matrix O (Fin r) ℂ,finrank ℂ (LinearMap.range (paperGammaMap1405 (paperRawPairK1716 u) G))≤
        finrank ℂ (LinearMap.range (paperGammaMap1405 (paperRawPairK1716 u) (paperRawGamma1716 u)))) ∧
      (∀ (G : Matrix O (Fin r) ℂ) (v : ∀i,paperRawPairK1716 u i),
        finrank ℂ (LinearMap.range (paperGammaMap1405 (paperRawPairK1716 u) G))=
          finrank ℂ (LinearMap.range (paperGammaMap1405 (paperRawPairK1716 u) (paperRawGamma1716 u))) →
        paperGammaMap1405 (paperRawPairK1716 u) G v=0 →
        finrank ℂ (LinearMap.range (paperSupport1405 (paperRawPairK1716 u) v))≤p) ∧
      ∀ (G : Matrix O (Fin r) ℂ) (v : ∀i,paperRawPairK1716 u i),
        finrank ℂ (LinearMap.range (paperGammaMap1405 (paperRawPairK1716 u) G))=
          finrank ℂ (LinearMap.range (paperGammaMap1405 (paperRawPairK1716 u) (paperRawGamma1716 u))) →
        paperGammaMap1405 (paperRawPairK1716 u) G v=0 →
        finrank ℂ (LinearMap.range (paperSupport1405 (paperRawPairK1716 u) v))=p →
        ∀i,g≤finrank ℂ ((paperRawPairK1716 u i)⊓LinearMap.range
          (paperSupport1405 (paperRawPairK1716 u) v) : Submodule ℂ (Fin a×Fin b→ℂ)) := by
  classical
  obtain ⟨p,w,u,F,hL,hQ,hP,hW,hPmax,hWmax⟩ :=
    paper_raw_pair_kernel_maxima1716 mu hr hMax q hHit
  let K := paperRawPairK1716 u
  let Γ := paperRawGamma1716 u
  let f := paperRawFRead1716 u F hL.2
  let P := LinearMap.range (paperSupport1405 K f)
  have hRead : paperSupport1405 K f=(paperLiteralSupport1550 F).mulVecLin :=
    paperRawFRead_support1716 u F hL.2
  have hdimP : finrank ℂ P=p := by
    change finrank ℂ (LinearMap.range (paperSupport1405 K f))=p
    rw [hRead]
    change (paperLiteralSupport1550 F).rank=p
    rw [←paperRawSupportProbe_eval1716 u F]
    exact hP
  have hdim (i : Fin r) : finrank ℂ (K i⊓P : Submodule ℂ (Fin a×Fin b→ℂ))=p-w := by
    have hh := paperLiteralRestriction_dim1550 (paperRawX1716 u) (paperRawY1716 u) F i
    dsimp only at hh
    have hR : (rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i*
        paperLiteralSupport1550 F).rank=w := by
      rw [←paperRawOwnerProbe_eval1716 u F i]
      exact hW i
    have hSP : (paperLiteralSupport1550 F).rank=p := by
      rw [←paperRawSupportProbe_eval1716 u F]
      exact hP
    rw [hR,hSP] at hh
    change w+finrank ℂ (K i⊓LinearMap.range (paperLiteralSupport1550 F).mulVecLin :
        Submodule ℂ (Fin a×Fin b→ℂ))=p at hh
    rw [←hRead] at hh
    change w+finrank ℂ (K i⊓P : Submodule ℂ (Fin a×Fin b→ℂ))=p at hh
    omega
  have hGamma (G : Matrix O (Fin r) ℂ) : finrank ℂ (LinearMap.range (paperGammaMap1405 K G))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) := by
    apply (paper_raw_gamma_rank_compare1716 u G Γ).mp
    rw [show paperRawChangeGamma1716 u Γ=u from paperRawChangeGamma_same1716 u,hL.1]
    exact hMax _
  have hWrite (G : Matrix O (Fin r) ℂ) (v : ∀ i,K i)
      (hG : finrank ℂ (LinearMap.range (paperGammaMap1405 K G))=
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
      (hv : paperGammaMap1405 K G v=0) :
      let u' := paperRawChangeGamma1716 u G
      let F' : PaperRawFVars1716 a b r→ℂ := fun t=>(v t.1).val t.2
      paperRawPairLayer1716 mu u' F' ∧
        paperSupport1405 K v=(paperLiteralSupport1550 F').mulVecLin := by
    dsimp only
    have h' := paperRawFWrite1716 u G v hv
    dsimp only at h'
    have hLow := (paper_raw_gamma_rank_compare1716 u Γ G).mpr hG.ge
    rw [show paperRawChangeGamma1716 u Γ=u from paperRawChangeGamma_same1716 u,hL.1] at hLow
    exact ⟨⟨le_antisymm (hMax _) hLow,h'.1⟩,h'.2⟩
  refine ⟨p,p-w,u,f,P,?_,rfl,paperRawFRead_gamma_zero1716 u F hL.2,hdimP,hdim,hGamma,?_,?_⟩
  · exact hQ
  · intro G v hG hv
    obtain ⟨hLayer,hRead'⟩ := hWrite G v hG hv
    rw [hRead']
    change (paperLiteralSupport1550 (fun t=>(v t.1).val t.2)).rank≤p
    rw [←paperRawSupportProbe_eval1716 (paperRawChangeGamma1716 u G)]
    exact hPmax _ _ hLayer
  · intro G v hG hv hp' i
    obtain ⟨hLayer,hRead'⟩ := hWrite G v hG hv
    let u' := paperRawChangeGamma1716 u G
    let F' : PaperRawFVars1716 a b r→ℂ := fun t=>(v t.1).val t.2
    have hP' : paperRawSupportRank1716 u' F'=p := by
      rw [paperRawSupportRank1716,paperRawSupportProbe_eval1716]
      change finrank ℂ (LinearMap.range (paperLiteralSupport1550 F').mulVecLin)=p
      rw [←hRead']
      exact hp'
    have hW' := hWmax u' F' hLayer hP' i
    rw [paperRawOwnerRank1716,paperRawOwnerProbe_eval1716] at hW'
    change (rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i*
      paperLiteralSupport1550 F').rank≤w at hW'
    have hh := paperLiteralRestriction_dim1550 (paperRawX1716 u) (paperRawY1716 u) F' i
    dsimp only at hh
    rw [paperRawSupportRank1716,paperRawSupportProbe_eval1716] at hP'
    rw [hP'] at hh
    change (rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i*
      paperLiteralSupport1550 F').rank+
      finrank ℂ (K i⊓LinearMap.range (paperLiteralSupport1550 F').mulVecLin :
        Submodule ℂ (Fin a×Fin b→ℂ))=p at hh
    rw [←hRead'] at hh
    change p-w≤finrank ℂ (K i⊓LinearMap.range (paperSupport1405 K v) :
        Submodule ℂ (Fin a×Fin b→ℂ))
    omega

#print axioms paper_raw_max_native_contact1716
end
end RectangularH3.PaperPencil
