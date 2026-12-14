import BlockGate

/-! §5 of the shared-pole manuscript. The two quotient comparisons use
only the exact integer slack and the size of the left remainder. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open WeightedMoments LocalParameters PartialTangent UnequalFloorWitness
  OrderedPathWitness DenseSupportWitness BinaryDetector DirectCapacity
set_option maxHeartbeats 4000000

theorem first_order (u k : ℕ) (hk:3≤k) (hA:0<u%k) :
    Order (u/k) ((u-1)/(k+3)) ((u-1)%(k+3)) (k+3-(u-1)%(k+3)) := by
  let d:=u/k
  let e:=(u-1)/(k+3)
  have hd:d*k+u%k=u:=Nat.div_add_mod' u k
  have he:e*(k+3)+(u-1)%(k+3)=u-1:=Nat.div_add_mod' (u-1) (k+3)
  have hr:=Nat.mod_lt (u-1) (by omega:0<k+3)
  have hi:d*k<(e+1)*(k+3):=by nlinarith only [hd,he,hr,hA,show u≤u-1+1 from by omega]
  change Order d e _ _
  rcases le_or_gt d e with h|h
  · exact .inl h
  have hj:d<2*(e+1):= by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le k)
    exact hi.trans_le (by nlinarith only [Nat.mul_le_mul_left (e+1) (show k+3≤2*k by omega)])
  rcases Nat.eq_zero_or_pos e with h₀|h₀
  · have h₁:d=1:=by omega
    rw [h₁,one_mul] at hd
    rw [h₀,zero_mul] at he
    exact .inr (.inr ⟨h₁,h₀,by omega⟩)
  · exact .inr (.inl ⟨h,by omega⟩)

theorem second_order (u k R J : ℕ) (hk:0<k) (hJ:0<J) (hR:0<R)
    (hs:u*J≤k*R+k) : Order (u/k) (R/J) (R%J) (J-R%J) := by
  let d:=u/k
  let e:=R/J
  have hd:d*k≤u:=Nat.div_mul_le_self _ _
  have he:e*J+R%J=R:=Nat.div_add_mod' R J
  have hr:=Nat.mod_lt R hJ
  have hi:d*J≤R+1:=by
    apply le_of_mul_le_mul_left _ hk
    nlinarith only [hs,Nat.mul_le_mul_right J hd]
  change Order d e _ _
  rcases le_or_gt d e with h|h
  · exact .inl h
  have hj:d≤e+1:=by
    apply le_of_mul_le_mul_right _ hJ
    nlinarith only [he,hr,hi]
  rcases Nat.eq_zero_or_pos e with h₀|h₀
  · have h₁:d=1:=by omega
    rw [h₁,one_mul] at hi
    rw [h₀,zero_mul] at he
    exact .inr (.inr ⟨h₁,h₀,by omega⟩)
  · exact .inr (.inl ⟨h,by omega⟩)

theorem split_capacity (u k R J b T q p : ℕ)
    (hq:q=3*u+2*k) (hb:b=2*u+k) (hp:p=3*R+J) (hT:T=2*R+J)
    (hs:0≤ slack b T q p) : u*J≤k*R+p := by
  have hi:q*T+p*b+u*J=3*b*T+k*R := by rw [hq,hb,hp,hT];ring
  have he:3*b*T≤q*T+p*(b+1) := by
    unfold slack at hs
    exact_mod_cast sub_nonneg.mp hs
  nlinarith only [hi,he]

theorem use_floors (u k R J b T q p : ℕ) (hk:0<k) (hJ:0<J)
    (hpq:p≤q)
    (hq:q=3*u+2*k) (hb:b=2*u+k) (hp:p=3*R+J) (hT:T=2*R+J)
    (hs:0≤ slack b T q p)
    (ho:Order (u/k) (R/J) (R%J) (J-R%J))
    (hr:u/k=R/J → Need (u/k) (u%k) (k-u%k) (R%J) (J-R%J) q p) :
    Witness b T q p := by
  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hJ
  apply block (u/k) (R/J) (u%k) (k-u%k) (R%J) (J-R%J) b T q p
    (Nat.sub_pos_of_lt (Nat.mod_lt u hk)) (Nat.sub_pos_of_lt (Nat.mod_lt R hJ)) hpq
    _ _ _ _ hs ho hr
  · rw [hl',hl];exact hq
  · rw [hl',hl];exact hb
  · rw [ht',ht];exact hp
  · rw [ht',ht];exact hT

/-- In the two-block regime every long left path has an extra donor. -/
def Extra : Prop := ∀ d a g B D q p : ℕ, 0<g → 4*g≤3*a → a≤q-p →
  q=3*((d+1)*a+d*g)+2*(a+g) → p=3*((d+1)*B+d*D)+(B+D) →
    Need d a g B D q p

theorem extra_need (proof:Extra) (u k R J q p : ℕ) (hk:0<k) (hJ:0<J)
    (hA:4*(k-u%k)≤3*(u%k)) (ha:u%k≤q-p)
    (hq:q=3*u+2*k) (hp:p=3*R+J)
    (he:u/k=R/J) :
    Need (u/k) (u%k) (k-u%k) (R%J) (J-R%J) q p := by
  obtain ⟨hl,hl'⟩:=euclidean_balanced_counts u k hk
  obtain ⟨ht,ht'⟩:=euclidean_balanced_counts R J hJ
  apply proof _ _ _ _ _ _ _ (Nat.sub_pos_of_lt (Nat.mod_lt u hk)) hA ha
  · rw [hl',hl];exact hq
  · rw [he,ht',ht];exact hp

#print axioms first_order
#print axioms second_order
#print axioms use_floors
#print axioms extra_need
end ResearchVerification.Friedland.RectH2.CommonFloor
