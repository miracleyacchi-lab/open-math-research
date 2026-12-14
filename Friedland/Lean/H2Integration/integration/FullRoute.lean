import SplitGates

/-! Full reduction for the two remaining regions of the rectangular parent.
Both local owner sets are glued on the same factor tuple. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity
  FourierPoles Chain
set_option maxHeartbeats 5000000
set_option maxRecDepth 7200

theorem extra_split (proof:Extra) (b c:ℕ) (hb:5≤b) (hs:b+1<c) (hc:c<2*(b-1))
    (ha:let r:=expected b c;let u:=2*b-r;let k:=2*r-3*b;4*(k-u%k)≤3*(u%k)) :
    BoundedWitness b c (expected b c) := by
  let r:=expected b c
  let k:=2*r-3*b
  let u:=2*b-r
  let T:=c-b-1
  let p:=b+u
  let R:=k-T
  let J:=3*T-2*k
  have hm:=global_path_parameters b c hb (by omega) hc
  obtain ⟨hu,hk,_,_,hq,hb',_,_,_,hS⟩:=hm
  change 0<u at hu
  change 0<k at hk
  change r=3*u+2*k at hq
  change b=2*u+k at hb'
  change 0≤ slack b c r r at hS
  change 4*(k-u%k)≤3*(u%k) at ha
  have hm:= Nat.mod_lt u hk
  have ha' : 0<u%k := by omega
  have h₃:3≤k:=by omega
  have hu₂ : 2≤u := by have := Nat.mod_le u k;omega
  have hTk : T<k := by
    have :=NarrowStrip.width_gap_le b c r (by omega) hc (NarrowStrip.rank_budget b c)
    unfold T k
    omega
  have hp:p+k=r:=by unfold p;omega
  have hT:b+1+T=c:=by unfold T;omega
  have h₁:slack b (b+1) r p=0:= by
    have hi:(r:ℤ)+p=3*(b:ℤ):=by omega
    unfold slack
    push_cast
    nlinarith only [congrArg (fun x:ℤ => x*(b+1)) hi]
  have h₂:0≤ slack b T r k:=by
    have hi:slack b (b+1) r p + slack b T r k=slack b c r r:= by
      have hj:(b:ℤ)+1+T=c:=by omega
      have hk':(p:ℤ)+k=r:=by omega
      unfold slack
      push_cast
      nlinarith only [congrArg (fun x:ℤ => r*x) hj,congrArg (fun x:ℤ => 3*b*x) hj,
        congrArg (fun x:ℤ => x*(b+1)) hk']
    omega
  have hL:Witness b (b+1) r p:=by
    have he:p=3*(u-1)+(k+3):=by unfold p;omega
    apply use_floors u k (u-1) (k+3) b (b+1) r p hk (by omega) (by omega)
      hq hb' he (by omega) h₁.ge (first_order u k h₃ ha')
    exact extra_need proof u k (u-1) (k+3) r p hk (by omega) ha (by omega) hq he
  have hR:Witness b T r k:=by
    by_cases hd:3*T≤2*k
    · exact partial_dense b T r k (by omega) (by omega) (by omega) hd
    have hr:0<R:=Nat.sub_pos_of_lt hTk
    have hj:0<J:=Nat.sub_pos_of_lt (by omega)
    have he:k=3*R+J:=by unfold R J;omega
    have ht:T=2*R+J:=by unfold R J;omega
    have hi:=split_capacity u k R J b T r k hq hb' he ht h₂
    apply use_floors u k R J b T r k hk hj (by omega)
      hq hb' he ht h₂ (second_order u k R J hk hj hr hi)
    exact extra_need proof u k R J r k hk hj ha (by unfold p at hp;omega) hq he
  rw [← hp] at hL hR
  have hw := SupportedGluing.two_blocks hL hR
  rw [hp,hT] at hw
  exact bounded_of_complex hw

/-- The remaining small-ratio case has positive common quotient.
All its inequalities are constraints on the local chart construction. -/
def Shared : Prop := ∀ d a g B D p : ℕ, 0<d → 0<g → 3*a<4*g →
  p=3*((d+1)*a+d*g)+2*(a+g) → p=3*((d+1)*B+d*D)+(B+D) →
    Need d a g B D p p

theorem lower_by_extra (proof:Extra) : LowerStrip := by
  intro b c hb hs hc r h₁ h₂ _ _ _ _
  have he:(2*b-r)%(2*r-3*b)=2*b-r :=Nat.mod_eq_of_lt (by omega)
  apply extra_split proof b c hb hs hc
  change 4*(2*r-3*b-(2*b-r)%(2*r-3*b))≤3*((2*b-r)%(2*r-3*b))
  rw [he];omega

theorem positive_by_charts (large:Extra) (small:Shared) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 := by
  intro b c hb _ hc r u k R J h
  obtain ⟨hs,he,_,hd⟩:=h
  obtain ⟨_,hk,_,hJ,hq,hb',hp,hc',_,hS⟩:=global_path_parameters b c hb (by omega) hc
  change 0<k at hk
  change 0<J at hJ
  change r=3*u+2*k at hq
  change r=3*R+J at hp
  change BoundedWitness b c r
  rcases le_or_gt (4*(k-u%k)) (3*(u%k)) with h|h
  · exact extra_split large b c hb hs hc h
  apply bounded_of_complex
  apply full_owner_witness
  apply use_floors u k R J b c r r hk hJ le_rfl hq hb' hp hc' hS (.inl he.le)
  intro _
  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hJ
  apply small _ _ _ _ _ _ hd (Nat.sub_pos_of_lt (Nat.mod_lt u hk)) h
  · rw [hl',hl];exact hq
  · rw [he,ht',ht];exact hp

theorem rect_from_charts (large:Extra) (small:Shared) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 :=
  rect_after_strip.mpr ⟨lower_by_extra large,positive_by_charts large small⟩

#print axioms extra_split
#print axioms lower_by_extra
#print axioms positive_by_charts
#print axioms rect_from_charts
end ResearchVerification.Friedland.RectH2.CommonFloor
