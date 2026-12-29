import Pair711
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
local instance (a b r : ℕ) : Fintype (MarkPairArm a b r) := by
  unfold MarkPairArm
  infer_instance

/-- A nonzero owner image has at least three dimensions. A full rank
    pair at every neighbour would kill every coordinate of that image. -/
theorem width712 {a b c mu p w:ℕ}{O:Type}[Fintype O]
    (ha:7≤a)(ab:a≤b)(hc:a+b-2+5≤c)(br:b≤expected a b c)
    (cap:∀u:PaperRawPairVars1716 a b (expected a b c) O→ℂ,
      ((paperRawKernelPoly1716 a b (expected a b c) O).map (eval u)).rank≤mu)
    (peak:HighTruePWPeak2227 (a:=a) (b:=b) (r:=expected a b c) O mu p w)
    (pw:0<w) : 3≤w := by
  classical
  let r:=expected a b c
  obtain ⟨v,G,old,_,_⟩:=peak.witness
  obtain ⟨qg,hitg,orbit⟩:=paper724_every_flag_point_on_one_mutual_guard_preserves_all_the_original_arm_orbits1727
    (h:=1) cap ⟨v,old.1⟩
  obtain ⟨q1,n1,arms⟩:=paper724_original_common_marks_supply_one_genuine_new_peer_in_every_surviving_quotient1651 ha ab hc br
  obtain ⟨q2,n2,bothHigh⟩:=paper724_true_original_kernel_and_genuine_high_arm_ranks_supply_mixed_rank1656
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
#print axioms width712
end
end RectangularH3.PaperPencil
