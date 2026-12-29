import Chain976
import Cross969
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 64000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance
theorem move977 {E I:Type} [AddCommGroup E] [Module ℂ E] {n:ℕ}
    (Z:Submodule ℂ E) (K T:I→Submodule ℂ E) (v y:Fin n↪I)
    (eq:∀i,K i=T i)
    (m:finrank ℂ (Z⊓⨅j,K (v j) : Submodule ℂ E)=finrank ℂ (Z⊓⨅j,K (y j) : Submodule ℂ E)):
    finrank ℂ (⊤⊓⨅j,(T (v j)).comap Z.subtype : Submodule ℂ Z)=
    finrank ℂ (⊤⊓⨅j,(T (y j)).comap Z.subtype : Submodule ℂ Z) := by
  have e:K=T:=funext eq
  subst K
  exact paper_original_uniform_subtype0031 Z T n v y m

theorem edge977 {a b c r mu p0 w p:ℕ} (hr:0<r)(ab:r≤a*b)(cr:c≤r)
    (br:b≤r)(ta:9≤a)(tb:9≤b)(mass:a*b-r≤(9)*(a+b-2-(9)+1))
    (rL:9+2≤a+b)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (top:r=expected a b c)(ha:7≤a)(ord:a≤b)(hc:a+b-2+5≤c)
    (er:r=3466) (ee:a*b-r=1745) (ec:c=433) (el:a+b-2=218) (ep:p=1727) (ew:w=216) : False := by
  classical
  let empty:Fin 0↪Fin r:=⟨Fin.elim0,fun v=>Fin.elim0 v⟩
  obtain ⟨ua,Fa,la',ea⟩:=att
  obtain ⟨dq,dqH,read⟩:=paper_empty_subset_kernel_guard_for_enlarged_dimension (m:=mx 0)
    (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) (mu:=mu) (fun u F hy=>ub u F hy 0 empty)
    ⟨ua,Fa,la',ea 0 empty⟩
  obtain ⟨nu,p',w',cap',pk,_,allq⟩:=paper_actual_peak_kernel_test_48_0031 hr ab cr bad
  obtain ⟨rfl,rfl,rfl⟩:=high_peaks_agree_across_genuine_layers2227 hr peak pk cap cap'
  obtain ⟨qg,hitg,orbit⟩:=guard875 cap ⟨ua,la'.1⟩ r
  obtain ⟨qt,nqt,TP⟩:=paper_native_terminal_of_true_ceil_mass (by decide:0<9) ta tb ab mass rL
  obtain ⟨qh,hitH,HP⟩:=paper724_all_original_live_Hj_at_every_record_on_the_genuine_two_h_peak1728_both
    (h:=8) (w:=w) top ha (ha.trans ord) hc br (by omega) ab (by omega) (by omega) cap ⟨ua,la'.1⟩
  obtain rfl:=top
  let r:=expected a b c
  obtain ⟨q1,n1,arms⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651 ha ord hc br
  let qm:=q1*qt
  let qr:=rename (Sum.inl:PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r (Fin (r-c))) qm
  have qr0:qr≠0:=fun z=>(mul_ne_zero n1 nqt)
      ((rename_eq_zero_iff_of_injective qm Sum.inl_injective).mp z)
  let A:=paperRawKernelPoly1716 a b r (Fin (r-c))
  obtain ⟨d,pd,lower⟩:=high_rank_guard_at_seed2135 A ua
  have hitM:paperKernelHit1550 A mu (rename Sum.inl qr):=
    high_raw_test_hit2135 A mu d (fun z=>pd (z ▸ map_zero _)) (fun u nz=>le_antisymm (cap u) (la'.1 ▸ lower u nz)) qr qr0
  have first:=paper_actual_kernel_test_product1550 A mu cap dq qg dqH hitg
  have prior:=paper_actual_kernel_test_product1550 A mu cap _ (rename Sum.inl qr) first hitM
  have joint:=paper_actual_kernel_test_product1550 A mu cap _ qh prior hitH
  obtain ⟨u,N,F,_,pass,layer,_,rW,inj,rad,f,hf,lift,_,R0,same,budget,uni⟩:=allq _ joint
  erw [map_mul,mul_ne_zero_iff] at pass
  obtain ⟨pass,live⟩:=pass
  erw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at pass
  have test:=pass.2
  erw [eval_rename] at test
  change eval u (rename Sum.inl qm)≠0 at test
  erw [eval_rename] at test
  unfold qm at test
  erw [map_mul,mul_ne_zero_iff] at test
  obtain ⟨x,y,_⟩:=arms (u ∘ Sum.inl) test.1
  have guards:=orbit u F layer pass.1.2
  have ez:finrank ℂ (ker R0ᵀ.mulVecLin)=p:=by
    have v:=paper_enlarged_dimension_from_raw_empty_at_any_point ab u F N _ R0 w inj rad lift rW same
    rw [read u F layer pass.1.1] at v;exact v.trans fix.symm
  have ranks (i:Fin r):finrank ℂ (total710 u F i)=w ∧ cell710 u F i i=0:=by
    have q:=dim710 u F layer.2 x y i
    exact ⟨q.1.trans (rW i),q.2⟩
  let K (i:Fin r):=ker ((rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N).mulVecLin
  let M:=paperLabelMatrix2135 K f
  let T (i:Fin r):=Nᵀ*paperRawArms2135 u i
  let Z:=ker R0ᵀ.mulVecLin
  let C (i:Fin r):=(ker (T i)ᵀ.mulVecLin).comap Z.subtype
  have tr(i:Fin r):(T i)ᵀ=(rawPairNormalConstraint (paperRawX1716 u) (paperRawY1716 u) i)*N:=by
    simp only [T,paperRawArms2135,Matrix.transpose_mul,Matrix.transpose_transpose]
  have eqK(i:Fin r):K i=ker (T i)ᵀ.mulVecLin:=by rw [tr]
  have hw:∀i,(Mᵀ*T i).rank=w:=hf.2.2.2
  have HJ:=HP u F live layer rW N M inj rad lift hw
  have plen:finrank ℂ (ker R0ᵀ.mulVecLin)=1727:=ez.trans ep
  have ecard:Fintype.card (Fin (a*b-r))=1745:=(Fintype.card_fin _).trans ee
  have zlen:= (dim975 R0 ecard plen).2
  have charge:1+r*w-c*finrank ℂ (ker R0ᵀ.mulVecLin)=866:=by
    change r=3466 at er;rw [plen,er,ew,ec]
  have bound:finrank ℂ (paperOwnerEvalSpan2135 R0 T)≤30220:=by
    change 1+r*w-c*finrank ℂ (ker R0ᵀ.mulVecLin)+finrank ℂ (paperOwnerEvalSpan2135 R0 T)≤
      finrank ℂ (ker R0ᵀ.mulVecLin)*finrank ℂ ((Fin (a*b-r)→ℂ)⧸ker R0ᵀ.mulVecLin) at budget
    rw [charge,plen,zlen] at budget
    omega
  refine chain976 R0 T M same ((Fintype.card_fin _).trans er) ecard plen
    (fun i=>(hw i).trans ew) bound ?_ ?_ ?_ ?_
  · intro n small v y
    have hn:n<r+1:=by omega
    exact move977 Z K (fun i=>ker (T i)ᵀ.mulVecLin) v y eqK (uni ⟨n,hn⟩ v y)
  · intro v
    apply eq_bot_iff.mpr
    intro z hz
    have H:N*ᵥz.val=0:=by
      apply TP (u ∘ Sum.inl) test.2 v
      intro i
      have mem:=(Submodule.mem_iInf _).mp hz.2 i
      change (T (v i))ᵀ.mulVecLin z.val=0 at mem
      rw [tr,Matrix.mulVecLin_mul,LinearMap.comp_apply] at mem
      exact mem
    change z=0
    exact Subtype.ext (inj (by simpa using H))
  · intro n pos low v nz
    cases n with
    | zero=>omega
    | succ t=>
      have sm:t<min a (min b r):=by simp only [lt_min_iff];omega
      have eq:finrank ℂ (⊤⊓⨅i,C (v i) : Submodule ℂ Z)=
          finrank ℂ (Z⊓⨅i,ker (T (v i))ᵀ.mulVecLin : Submodule ℂ (Fin (a*b-r)→ℂ)):=by
        rw [top_inf_eq]
        exact paper_actual_intersection_dimension_p60 Z (fun i=>ker (T (v i))ᵀ.mulVecLin)
      have hp:=HJ ⟨t,sm⟩ (by change t+1≤8+1;omega) v Z (lt_of_lt_of_eq nz eq)
      have price:a+b-2-w=2:=by omega
      rw [price] at hp
      rw [same]
      exact hp
  · intro i J miss W sub
    have small:J.card≤r:=(Finset.card_le_univ J).trans_eq (Fintype.card_fin _)
    have X:=cross969 u F N M R0 lift guards ranks same i J miss small W sub
    rw [ew] at X
    exact X
#print axioms edge977
end
end RectangularH3.PaperPencil
