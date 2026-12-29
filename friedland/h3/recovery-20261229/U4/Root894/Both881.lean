import Plane879
import Span728
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance


theorem growth881 {a b c r j mu p0 w p:ℕ} (hr:0<r)(ab:r≤a*b)(cr:c≤r)
    (br:b≤r)(ta:j+1≤a)(tb:j+1≤b)(mass:a*b-r≤(j+1)*(a+b-2-(j+1)+1))
    (rL:j+1+2≤a+b)(room:a*b-r+(j+1+1)≤r)(bad:¬GridSpan a b c r)
    (mx:Fin (r+1)→ℕ)(fix:p=a*b-r+r*w+r-mx 0)
    (cap:∀u:PaperRawPairVars1716 a b r (Fin (r-c))→ℂ,((paperRawKernelPoly1716 a b r (Fin (r-c))).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=r) (Fin (r-c)) mu p0 w)
    (ub:∀u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F→
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank≤mx t)
    (att:∃u F,paperRawPairLayer1716 (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) mu u F ∧
      ∀(t:Fin (r+1))(s:Fin t.val↪Fin r),((paperRawSubsetPolyP60 a b r t.val (Fin (r-c)) s).map (eval (Sum.elim u F))).rank=mx t)
    (top:r=expected a b c)(ha:7≤a)(ord:7≤b)(hc:a+b-2+5≤c)(pw:0<w) :
    3≤w ∧ p≤staircase877 w (j+1):=by
  classical
  have hw:3≤w:=by subst r;exact width712_both ha ord hc br cap peak pw
  refine ⟨hw,?_⟩
  let empty:Fin 0↪Fin r:=⟨Fin.elim0,fun v=>Fin.elim0 v⟩
  obtain ⟨ua,Fa,la',ea⟩:=att
  obtain ⟨dq,dqH,read⟩:=paper_empty_subset_kernel_guard_for_enlarged_dimension (m:=mx 0)
    (a:=a) (b:=b) (r:=r) (O:=Fin (r-c)) (mu:=mu) (fun u F hy=>ub u F hy 0 empty)
    ⟨ua,Fa,la',ea 0 empty⟩
  obtain ⟨nu,p',w',cap',pk,_,allq⟩:=paper_actual_kernel_peak_negative_49_rows0031 (t:=j+1) hr ab cr room bad
  obtain ⟨rfl,rfl,rfl⟩:=high_peaks_agree_across_genuine_layers2227 hr peak pk cap cap'
  obtain ⟨qg,hitg,orbit⟩:=guard875 cap ⟨ua,la'.1⟩ j
  obtain ⟨qt,nqt,TP⟩:=paper_native_terminal_of_true_ceil_mass (Nat.zero_lt_succ j) ta tb ab mass rL
  subst r
  let r:=expected a b c
  obtain ⟨q1,n1,arms⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651_both ha ord hc br
  let qm:=q1*qt
  let qr:=rename (Sum.inl:PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r (Fin (r-c))) qm
  have qr0:qr≠0:=fun z=>(mul_ne_zero n1 nqt)
      ((rename_eq_zero_iff_of_injective qm Sum.inl_injective).mp z)
  let A:=paperRawKernelPoly1716 a b r (Fin (r-c))
  obtain ⟨d,pd,lower⟩:=high_rank_guard_at_seed2135 A ua
  have hitM:paperKernelHit1550 A mu (rename Sum.inl qr):=
    high_raw_test_hit2135 A mu d (fun z=>pd (z ▸ map_zero _)) (fun u nz=>le_antisymm (cap u) (la'.1 ▸ lower u nz)) qr qr0
  have first:=paper_actual_kernel_test_product1550 A mu cap dq qg dqH hitg
  have joint:=paper_actual_kernel_test_product1550 A mu cap _ (rename Sum.inl qr) first hitM
  obtain ⟨u,N,F,_,pass,layer,_,rW,inj,rad,f,hf,lift,_,R0,same,_,_⟩:=allq _ joint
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
  let mark:=Fin.castLEEmb (by omega:j+1≤expected a b c)
  have term:=TP (u ∘ Sum.inl) test.2 mark
  rw [←ez]
  exact plane879 u F N _ R0 mark inj lift term guards ranks same hf.2.2.2
#print axioms growth881
end
end RectangularH3.PaperPencil
