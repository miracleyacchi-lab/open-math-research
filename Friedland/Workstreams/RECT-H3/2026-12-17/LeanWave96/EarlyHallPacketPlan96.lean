import EarlyFullPrefixPackets96
import EarlyPhysicalPacketPlan96

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- The original numerical THIRD_GAP §2 hypotheses produce one simultaneous
legal plan, covering all original receiver and sender labels. -/
theorem physical_hall_packet_plan96 {n a P : Nat}
    (hn : 4≤n) (ha : 8≤a) (hna : n≤a) (hP : 0<P)
    (own : Fin n ↪ Fin a) (S : Fin n → Nat) (Q : Fin a → Nat) (s q : Nat)
    (hS : ∀ i, S i≤s) (hQ : ∀ g, Q g≤q)
    (balance : (∑ i, S i)=∑ g, Q g)
    (hminS : ∀ i, ((a-1)/n+2)*(2*P-1)≤S i)
    (hminQ : ∀ g, 2*(2*P-1)≤Q g)
    (h₁ : (a+n-1)*(2*P-1)+(s+2*q)≤∑ g, Q g)
    (h₂ : (a+n-1)*(2*P-1)+(2*s+q)≤∑ g, Q g) :
    Nonempty (PhysicalPacketPlan96 S Q P (cyclicAllowed own (fullSuccessor own))) := by
  obtain ⟨p,leaves,e,he,h0,hend,paidSrc,paidDst,route,hpaid,hlegal,hexh,hsize,
    cap,ds,dq,hq,mp,hperm,hmarg,hres⟩ :=
    physical_paid_prefix_packets96 hn ha hna hP own S Q s q hS hQ balance hminS hminQ h₁ h₂
  refine ⟨paidResidualPacketPlan96 p S Q e _ hP _ hq dq route hlegal hsize
    (paidEdgeSrc93 leaves) (fun r => (mp.symm r).1) paidDst ?_ hexh ?_⟩
  · intro u
    obtain ⟨hs,_,hd,hv,hb,hr,_⟩ := hpaid u
    exact ⟨hd,hv,hb,(congrArg Sigma.fst hr).trans hs⟩
  · intro g k i
    exact (hres g k i).2

#print axioms physical_hall_packet_plan96
end RectangularH3.EarlyTransport46
