import ThirdPacketAddressDataNext
import EarlyPhysicalPacketPlanCore96

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- The verified address payload uses the same fields in the same types as
PhysicalPacketPlan96; this wrapper adds no second allocation choice. -/
noncomputable def physicalPacketPlan96_of_allocations_next {n : ℕ} {G : Type} [Fintype G]
    (P : ℕ) (hP : 0<P) (A : Fin n → G → ℕ) (M : Fin n → ℕ) (Q : G → ℕ)
    (ok : Fin n → G → Prop)
    (row : ∀ i, (∑ g, A i g)=M i) (col : ∀ g, (∑ i, A i g)=Q g)
    (hsizes : ∀ i g, A i g=0 ∨ P≤A i g)
    (hlegal : ∀ i g, 0<A i g → ok i g) : PhysicalPacketPlan96 M Q P ok :=
  let p := thirdPacketAddressData_of_allocations_next P hP A M Q ok row col hsizes hlegal
  ⟨p.Packet,p.sz,p.dst,p.src,p.start,p.addr,p.route,p.sizes,p.address,p.origin,p.legal⟩

#print axioms physicalPacketPlan96_of_allocations_next
end RectangularH3.EarlyTransport46
