import Both727
namespace RectangularH3.PaperPencil
open Matrix LinearMap Module Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxRecDepth 34000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false
local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) := by
  unfold RectangularH3.SharedSpine.MarkPairArm
  infer_instance

local instance (K : Type) [Fintype K] [DecidableEq K] : Fintype (RectangularH3.PaperPencil.HighOff2227 K) := by
  unfold RectangularH3.PaperPencil.HighOff2227
  infer_instance
local instance (K R B : Type) [DecidableEq K] [DecidableEq R] [DecidableEq B] : DecidableEq (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance
local instance (K R B : Type) [Fintype K] [Fintype R] [Fintype B] [DecidableEq K] : Fintype (RectangularH3.PaperPencil.HighRealRows2227 K R B) := by
  unfold RectangularH3.PaperPencil.HighRealRows2227 RectangularH3.PaperPencil.HighOff2227
  infer_instance

-- Width712
theorem width712_both {a b c mu p w:ℕ}{O:Type}[Fintype O]
    (ha:7≤a)(ab:7≤b)(hc:a+b-2+5≤c)(br:b≤expected a b c)
    (cap:∀u:PaperRawPairVars1716 a b (expected a b c) O→ℂ,
      ((paperRawKernelPoly1716 a b (expected a b c) O).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=expected a b c) O mu p w)
    (pw:0<w) : 3≤w := by
  classical
  let r:=expected a b c
  obtain ⟨v,G,old,_,_⟩:=peak.witness
  obtain ⟨qg,hitg,orbit⟩:=paper724_every_flag_point_on_one_mutual_guard_preserves_all_the_original_arm_orbits1727
    (h:=1) cap ⟨v,old.1⟩
  obtain ⟨q1,n1,arms⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651_both ha ab hc br
  obtain ⟨q2,n2,bothHigh⟩:=paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656_both
    (h:=1) (O:=O) ha ab hc br
  obtain ⟨u,F,layer,pass,test,_,rW,unif⟩:=paper724_true_bidirectional_prefix_uniformity_and_marks_on_the_same_pw_peak1638
    (h:=1) peak cap (q1*q2) (mul_ne_zero n1 n2) qg hitg
  erw [map_mul,mul_ne_zero_iff] at test
  obtain ⟨x,y,_⟩:=arms (u ∘ Sum.inl) test.1
  have same:= (orbit u F layer pass).2
  let i:Fin r:=⟨0,by omega⟩
  have de := dim710 u F layer.2 x y
  have eq : finrank ℂ (total710 u F i)=w := (de i).1.trans (rW i)
  have pos : 0<finrank ℂ (total710 u F i) := eq.symm ▸ pw
  obtain ⟨j,ji,less⟩:=smaller711 u F layer.2 i pos
  rw [eq] at less
  obtain ⟨k,l,ok⟩:=nontrivial711 u F pos
  have lk:l≠k:=by intro h;subst l;exact ok (de k).2
  have zero (t:Fin r) (s:Fin 1↪Fin r) (ne:∀d,s d≠t) :
      finrank ℂ (pair711 u F t (s 0))<w:=by
    have h:=same t i s (singleton711 j) ne (fun _=>ji)
    rw [rank711,rank711] at h
    rw [h];exact less
  have two:2≤w := lt_of_le_of_lt (nonzero711 u F k l ok) (zero k (singleton711 l) (fun _=>lk))
  have atLeast (flip:Bool) (o t:Fin r) (nm:paper724WholeSourceArm1635 flip o t u F≠0) :
      1≤paper724WholeRank1657 u F o flip:=by
    by_contra! lo
    let S:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip o t u F))
    have mem:paper724WholeSourceArm1635 flip o t u F∈S:=subset_span ⟨t,rfl⟩
    have se:finrank ℂ S=0:=show paper724WholeRank1657 u F o flip=0 by omega
    rw [Submodule.finrank_eq_zero.mp se] at mem
    exact nm mem
  rcases paper724_one_and_the_same_low_orientation_or_all_owners_genuinely_high1657 u F i unif with low|low|high
  · exact absurd (low l) (not_lt.mpr (atLeast false l k ok))
  · exact absurd (low k) (not_lt.mpr (atLeast true k l ok))
  obtain ⟨s,ne,pair⟩:=bothHigh u F i test.2 layer.2 (by rw [rW];exact two) (high i) (fun d fl=>unif d fl i i)
  rw [rank711] at pair
  have small:=zero i s ne
  omega

-- Peak716
theorem fresh716_both {a b c r j mu p0 w p:ℕ} (hr:0<r)(ab:r≤a*b)(cr:c≤r)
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
    3≤w ∧ p≤w+j*(w-2):=by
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
  obtain ⟨qg,hitg,orbit⟩:=paper724_every_flag_point_on_one_mutual_guard_preserves_all_the_original_arm_orbits1727
    (h:=1) cap ⟨ua,la'.1⟩
  obtain ⟨qt,nqt,TP⟩:=paper_native_terminal_of_true_ceil_mass (Nat.zero_lt_succ j) ta tb ab mass rL
  subst r
  let r:=expected a b c
  obtain ⟨q1,n1,arms⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651_both ha ord hc br
  obtain ⟨q2,n2,bothHigh⟩:=paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656_both
    (h:=1) (O:=Fin (r-c)) ha ord hc br
  let qm:=q1*q2*qt
  let qr:=rename (Sum.inl:PaperPairOnly2135 a b r→PaperRawPairVars1716 a b r (Fin (r-c))) qm
  have qr0:qr≠0:=fun z=>(mul_ne_zero (mul_ne_zero n1 n2) nqt)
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
  erw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at test
  obtain ⟨x,y,_⟩:=arms (u ∘ Sum.inl) test.1.1
  obtain ⟨unif,pairs⟩:=orbit u F layer pass.1.2
  have ez:finrank ℂ (ker R0ᵀ.mulVecLin)=p:=by
    have v:=paper_enlarged_dimension_from_raw_empty_at_any_point ab u F N _ R0 w inj rad lift rW same
    rw [read u F layer pass.1.1] at v;exact v.trans fix.symm
  let i:Fin r:=⟨0,hr⟩
  have eq : finrank ℂ (total710 u F i)=w:= (dim710 u F layer.2 x y i).1.trans (rW i)
  have pos : 0<finrank ℂ (total710 u F i) := eq.symm ▸ pw
  obtain ⟨k,l,ok⟩:=nontrivial711 u F pos
  have atLeast (flip:Bool) (o t:Fin r) (nm:paper724WholeSourceArm1635 flip o t u F≠0) :
      1≤paper724WholeRank1657 u F o flip:=by
    by_contra! lo
    let S:=span ℂ (Set.range (fun t=>paper724WholeSourceArm1635 flip o t u F))
    have mem:paper724WholeSourceArm1635 flip o t u F∈S:=subset_span ⟨t,rfl⟩
    have se:finrank ℂ S=0:=show paper724WholeRank1657 u F o flip=0 by omega
    rw [Submodule.finrank_eq_zero.mp se] at mem
    exact nm mem
  rcases paper724_one_and_the_same_low_orientation_or_all_owners_genuinely_high1657 u F i unif with low|low|high
  · exact absurd (low l) (not_lt.mpr (atLeast false l k ok))
  · exact absurd (low k) (not_lt.mpr (atLeast true k l ok))
  obtain ⟨s,ne,pair⟩:=bothHigh u F i test.1.2 layer.2 (by rw [rW];omega) (high i) (fun d fl=>unif d fl i i)
  have bound (m n:Fin r) (nm:n≠m) : 2≤finrank ℂ (pair711 u F m n):=by
    have h:=pairs m i (singleton711 n) s (fun _=>nm) ne
    rw [←h] at pair
    rw [rank711] at pair
    exact pair.ge
  let mark:=Fin.castLEEmb (by omega:j+1≤expected a b c)
  have term:=TP (u ∘ Sum.inl) test.2 mark
  rw [←ez]
  exact plane715 u F N _ R0 mark (by omega:w≥2) inj lift term bound same hf.2.2.2

#print axioms fresh716_both
end
end RectangularH3.PaperPencil

namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange PaperPencil V24U2
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 32000000
variable {a b c j : ℕ}



theorem both728 (ha : 19≤a) (ab : 7≤b) (kb : j+1≤b) (price : c*deficit a b c≤expected a b c*L a b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c) (hj : 2≤j) (ka : j+1<a)
    (len : 2*(j+1)-3+j≤L a b)
    (room : deficit a b c+(j+2)≤expected a b c)
    (mark : Fin (j+1) ↪ Fin (expected a b c))
    (bank : Paper721ActualWholeAliasedBank1753 a b (expected a b c)
      (Fin (expected a b c-c)) (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark)
    (pay : pay700 (L a b) (deficit a b c) c j)
    (small : scan717 (L a b) (deficit a b c) c (expected a b c) j=true) :
    GridSpan a b c (expected a b c) := by
  classical
  by_contra bad
  have ll : L a b+2=a+b := by unfold L;omega
  have lo : L a b<c := by omega
  have eq : expected a b c+deficit a b c=a*b := by unfold deficit at *;omega
  have cr : c≤expected a b c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans price
  have hr : 0<expected a b c := by omega
  have rb : expected a b c≤a*b := by omega
  have E0 : 0<a*b-expected a b c := by omega
  have br:=budget692_both (by omega : 7≤a) ab edge
  have base : a+b-2≤a*b-expected a b c := by unfold deficit at big;omega
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att,_⟩ :=
    paper_true_any_k_physical_record_gives_small_w_B2_at_original_peak (k:=j) hr rb cr E0 ka.le kb bad mark bank
  obtain ⟨mass,hb,ha',hc,h98⟩:=pay
  have pe' : p≤deficit a b c:=pe
  have Eeq : deficit a b c=a*b-expected a b c:=rfl
  by_cases high : 2*j≤w
  · obtain ⟨wl,s49,s50⟩:=paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730_both
      (τ:=j+1) (h:=j) hr rb cr (by omega) (by omega) (by omega) ka.le kb le_rfl
      (by omega) ka.le kb base mass (by omega) room
      bad mx pc wp pe fix cap peak ub att (by omega) price E0 rfl (by omega) ab edge high mark bank
    have lim := restrict673 (k:=j+1) (t:=j+1) (D:=1+expected a b c*w-c*p)
      (by omega) big lo price wl.le wp pe' (by omega) le_rfl ha' (by simpa using hb)
      (by simpa using hc) h98 (by omega) (fun _=>s49) (s50.trans (Nat.le_add_right _ _))
    omega
  have thin (pw:0<w) : 3≤w ∧ p≤w+j*(w-2):=
    fresh716_both (j:=j) hr rb cr (by omega) ka.le kb mass (by omega) room bad mx fix cap peak ub att
      rfl (by omega) ab edge pw
  have cover:=read717 small (show w<2*j by omega)
  rcases cover with dead|dead|test
  · have :=thin (by omega);omega
  · have :=thin (by omega);omega
  have right : p≤(if w=0 then deficit a b c else min (deficit a b c) (w+j*(w-2))) := by
    split
    · exact pe'
    exact le_min pe' (thin (by omega)).2
  have short:=bounded_sound (B:=charge705 (L a b) j w) (lo:=w) (by omega:0<c) wp pe' test wp right
  have best := cycle704_both (h:=j) hr rb cr (by omega) ka.le kb bad mx pc wp pe fix cap peak ub att E0
    rfl (by omega) ab edge (by omega) len mark bank
  exact (not_lt_of_ge best) short

#print axioms both728
end RectangularH3.Upper.Ridge
