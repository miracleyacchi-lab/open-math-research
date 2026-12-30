import SelectedActualStrong49Core2039

/- SOURCE CANDIDATE: original Sharp699 all-q flag proof, but using actual
   projected owner-span open rather than strong directness. Needs only
   minimal terminal tau and uses the same actual raw peak. -/
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

theorem qrLiveLoss49AtActualPeak2039
    {a b c r τ mu p w:ℕ}
    (hr:0<r)(hab:r≤a*b)(cr:c≤r)
    (ht:0<τ)(ta:τ≤a)(tb:τ≤b)
    (mass:a*b-r≤τ*(a+b-2-τ+1))
    (minimal:∀ j,0<j→j<τ→j*(a+b-2-j+1)<a*b-r)
    (rL:τ+2≤a+b)(room:a*b-r+(τ+1)≤r)(bad:¬GridSpan a b c r)
    (hμ:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p w)
    :
    ∀q:MvPolynomial (PaperRawPairVars1716 a b r (Fin (r-c))⊕PaperRawFVars1716 a b r) ℂ,
      paperKernelHit1550 (paperRawKernelPoly1716 a b r (Fin (r-c))) mu q →
      ∃ (u : PaperRawPairVars1716 a b r (Fin (r-c))→ℂ) (N : Matrix (Fin a×Fin b) (Fin (a*b-r)) ℂ)
        (F : PaperRawFVars1716 a b r→ℂ) (k : ℕ),eval (Sum.elim u F) q≠0 ∧
        paperRawPairLayer1716 mu u F ∧ paperRawSupportRank1716 u F=p ∧ (∀i,paperRawOwnerRank1716 u F i=w) ∧
        Function.Injective N.mulVec ∧ range N.mulVecLin=ker (RectangularH3.SharedSpine.highRadial2135 (paperRawX1716 u) (paperRawY1716 u)).mulVecLin ∧
        let K (i : Fin r):=ker ((RectangularH3.SharedSpine.rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
        let T (i : Fin r):=Nᵀ*paperRawArms2135 u i
        ∃ f : ∀i,K i,paperPhysicalLayer2135 K T k p (fun _=>w) (paperRawGamma1716 u) f ∧
          N*paperLabelMatrix2135 K f=paperLiteralSupport1550 F ∧
          ∃(n : ℕ) (R0 : Matrix (Fin (a*b-r)) (Fin n) ℂ),
            range R0.mulVecLin=paperPhysicalS2135 T (paperLabelMatrix2135 K f) ∧
            let Z:=ker R0ᵀ.mulVecLin
            let Φ:=finrank ℂ (paperOwnerEvalSpan2135 R0 T);let z:=finrank ℂ ((Fin (a*b-r)→ℂ)⧸Z)
            (1+r*w-c*finrank ℂ Z)+Φ≤finrank ℂ Z*z ∧
            (1+r*w-c*finrank ℂ Z)+(finrank ℂ Z-w)*((a+b-2-(τ-2))-w)≤w*z :=by
  classical
  obtain ⟨nu,p',w',cap',pk,_,allq⟩:=paper_actual_kernel_peak_negative_49_rows0031 (t:=τ) hr hab cr room bad
  obtain ⟨rfl,rfl,rfl⟩:=high_peaks_agree_across_genuine_layers2227 hr peak pk hμ cap'
  obtain ⟨u0,F0,layer,_,_⟩:=peak.witness
  obtain ⟨qh,nh,HP⟩:=paper_true_all_selected_Hj_open_p60 hab
  obtain ⟨qt,nqt,TP⟩:=paper_native_terminal_of_true_ceil_mass ht ta tb hab mass rL
  intro q hq
  let qH:=qh*qt
  let qraw:=rename (Sum.inl : PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r (Fin (r-c))) qH
  have raw_ne : qraw≠0:=fun h=>mul_ne_zero nh nqt
    ((rename_eq_zero_iff_of_injective qH Sum.inl_injective).mp h)
  let A:=paperRawKernelPoly1716 a b r (Fin (r-c))
  obtain ⟨s0,ns,hmax⟩:=high_rank_guard_at_seed2135 A u0
  have rank0 : (A.map (eval u0)).rank=mu:=layer.1
  have rawHit : paperKernelHit1550 A mu (rename Sum.inl qraw):=
    high_raw_test_hit2135 A mu s0 (fun h=>ns (h ▸ map_zero _)) (fun v hv=>le_antisymm (hμ v) (rank0 ▸ hmax v hv)) qraw raw_ne
  have joint:=paper_actual_kernel_test_product1550 A mu hμ q (rename Sum.inl qraw) hq rawHit
  obtain ⟨u,N,F,k,hnz,hLayer,hP,hW,hN,hRad,f,hf,hF,n,R0,hR,h48,s,hs,dec,row⟩:=allq _ joint
  erw [map_mul,mul_ne_zero_iff] at hnz
  have rawtests:eval (u ∘ Sum.inl) qH≠0:=by
    have z:=hnz.2
    erw [eval_rename] at z
    change eval u qraw≠0 at z
    unfold qraw at z
    erw [eval_rename] at z
    exact z
  have tests:eval (u ∘ Sum.inl) qh≠0 ∧ eval (u ∘ Sum.inl) qt≠0:=by
    unfold qH at rawtests
    erw [map_mul,mul_ne_zero_iff] at rawtests
    exact rawtests
  have hQ:=tests.2
  let K (i : Fin r):=ker ((RectangularH3.SharedSpine.rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
  let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
  let Z:=ker R0ᵀ.mulVecLin
  let C (i:Fin r):=(ker (T i)ᵀ.mulVecLin).comap Z.subtype
  have hpair (i:Fin r) : (T i)ᵀ=(RectangularH3.SharedSpine.rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N:=by
    simp only [T,paperRawArms2135,Matrix.transpose_mul,Matrix.transpose_transpose]
  let M:=paperLabelMatrix2135 K f
  let S:=range R0.mulVecLin
  let v(j:ℕ):=finrank ℂ (paperFlagSpace0031 C s j)
  have terminal:paperFlagSpace0031 C s τ=⊥:=by
    apply eq_bot_iff.mpr;intro z hz
    have H:(N*ᵥz.val)=0:=by
      apply TP (u ∘ Sum.inl) hQ (paperFlagPrefix0031 s hs (by omega:τ≤τ+1))
      intro i
      have mem:=(Submodule.mem_iInf _).mp hz.2 i
      change (T (s i.val))ᵀ.mulVecLin z.val=0 at mem
      rw [hpair,Matrix.mulVecLin_mul,LinearMap.comp_apply] at mem
      exact mem
    change z=0;exact Subtype.ext (hN (by simpa using H))
  have hw':∀i,(Mᵀ*T i).rank=w:=hf.2.2.2
  have HJ:=HP (Fin (r-c)) u N tests.1 hN M w hw'
  have actual(j:ℕ)(pos:0<j)(jt:j<τ)(_nz:0<v j):
      j*((a+b-2-(τ-2))-w)≤finrank ℂ (⨆i:Fin j,S⊓range (T (s i.val)).mulVecLin :Submodule ℂ (Fin (a*b-r)→ℂ)):=by
    cases j with
    | zero=>omega
    | succ t=>
      have sm:t<min a (min b r):=by simp only [lt_min_iff];omega
      let emb:=paperFlagPrefix0031 s hs (by omega:t+1≤τ+1)
      let P (i:Fin (t+1)):=Submodule.map (T (emb i)).mulVecLin (Mᵀ*T (emb i)).mulVecLin.ker
      have lower:=HJ ⟨t,sm⟩ emb
      change min (a*b-r) ((t+1)*(a+b-(t+1)-1)) ≤
        (t+1)*w+finrank ℂ (⨆ i,P i : Submodule ℂ (Fin (a*b-r)→ℂ)) at lower
      have hdim:(t+1)*(a+b-2-(t+1)+1)<a*b-r:=minimal (t+1) (by omega) (by omega)
      have eq:a+b-(t+1)-1=a+b-2-(t+1)+1:=by omega
      rw [eq,min_eq_right hdim.le] at lower
      have sub:(⨆ i,P i : Submodule ℂ (Fin (a*b-r)→ℂ))≤
        ⨆i:Fin (t+1),S⊓range (T (emb i)).mulVecLin:=by
        apply iSup_le
        intro i
        apply le_iSup_of_le i
        apply le_inf
        · change P i≤range R0.mulVecLin
          rw [hR]
          exact le_iSup (fun j=>Submodule.map (T j).mulVecLin (Mᵀ*T j).mulVecLin.ker) (emb i)
        · rintro _ ⟨x,hx,rfl⟩
          exact ⟨x,rfl⟩
      have su:=Submodule.finrank_mono sub
      have coef:a+b-2-(τ-2)≤a+b-2-(t+1)+1:=by omega
      have big:=Nat.mul_le_mul_left (t+1) coef
      change _ ≤ finrank ℂ (⨆ j:Fin (t+1),S⊓range (T (emb j)).mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ))
      rw [Nat.mul_sub]
      omega
  have h0:v τ=0:=by dsimp only [v];rw [terminal,finrank_bot]
  have sharp:=paper_original_sharp49_from_true_direct_H R0 T M (a+b-2-(τ-2)) w (1+r*w-c*finrank ℂ Z) τ s hR hw'
    h0 actual dec row h48
  exact ⟨u,N,F,k,hnz.1,hLayer,hP,hW,hN,hRad,f,hf,hF,n,R0,hR,h48,sharp⟩
#print axioms qrLiveLoss49AtActualPeak2039
end
end RectangularH3.PaperPencil
