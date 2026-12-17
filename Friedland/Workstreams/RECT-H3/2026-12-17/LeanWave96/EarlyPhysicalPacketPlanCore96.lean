import EarlyPacketCyclicSlots96

namespace RectangularH3.EarlyTransport46

/-- One class's original-label packing. All original receiver positions
are represented exactly once by packet-offset pairs and use a single actual
route. Zero-sized paid edges have no offsets. -/
structure PhysicalPacketPlan96 {I G : Type} (S : I → ℕ) (Q : G → ℕ)
    (P : ℕ) (ok : I → G → Prop) where
  Packet : Type
  sz : Packet → ℕ
  dst : Packet → G
  src : Packet → I
  start : Packet → ℕ
  addr : (Σ t, Fin (sz t)) ≃ (Σ g, Fin (Q g))
  route : (Σ g, Fin (Q g)) ≃ (Σ i, Fin (S i))
  sizes : ∀ t, sz t = 0 ∨ P ≤ sz t ∧ sz t ≤ 2*P-1
  address : ∀ t i, (addr ⟨t,i⟩).1 = dst t ∧
    (addr ⟨t,i⟩).2.val = start t + i.val
  origin : ∀ t i, (route (addr ⟨t,i⟩)).1 = src t
  legal : ∀ x, ok (route x).1 x.1

end RectangularH3.EarlyTransport46
