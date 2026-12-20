import ThirdGridReceiptBridgeNext

namespace RectangularH3.EarlyTransport46

structure ThirdVerifiedAllocationPack where
  a : ℕ
  rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))
  domain : 3≤a
  sound : ∀ x ∈ rows, allocReceiptNext a x.1 x.2.1 x.2.2

def ThirdVerifiedAllocationPack.hit (p : ThirdVerifiedAllocationPack) (a b : ℕ) : Prop :=
  p.a = a ∧ ∃ x ∈ p.rows, x.1=b

theorem ThirdVerifiedAllocationPack.grid {p : ThirdVerifiedAllocationPack} {a b : ℕ}
    (hit : p.hit a b) : GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  obtain ⟨rfl,x,hx,rfl⟩ := hit
  exact grid_of_allocReceipt_next p.domain (p.sound x hx)

theorem grid_of_verified_alloc_packs_next (ps : List ThirdVerifiedAllocationPack) {a b : ℕ}
    (hit : ∃ p ∈ ps, p.hit a b) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  obtain ⟨p,_,hp⟩ := hit
  exact p.grid hp

#print axioms grid_of_verified_alloc_packs_next
end RectangularH3.EarlyTransport46
