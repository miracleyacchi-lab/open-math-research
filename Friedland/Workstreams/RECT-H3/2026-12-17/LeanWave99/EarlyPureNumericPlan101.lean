import EarlyThirdGapFrame96
import EarlyPureSlotLists98

/-! THIRD_GAP §2 (1): legal packet plans on the original cyclic owner
set. A class enumeration is just a reindexing, not an extra transport
or a different owner order. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Equal class totals and the two Hall bounds produce the literal
cyclic packet plan prepared for the pure geometric terminal. -/
theorem pure_cyclic_plans_of_numeric101 {a : ℕ} {J : Type} [Fintype J]
    (ha : 8 ≤ a) (M : Fin a → ℕ) (d : Fin a → J) (Q : J → Fin a → ℕ)
    (n w Smax Qmax : J → ℕ)
    (cls : ∀ j, Fin (n j) ≃ {i : Fin a // d i = j})
    (hn : ∀ j, 4 ≤ n j) (hna : ∀ j, n j ≤ a)
    (hS : ∀ j i, M (cls j i).val ≤ Smax j) (hQ : ∀ j g, Q j g ≤ Qmax j)
    (balance : ∀ j, (∑ i, M (cls j i).val) = ∑ g, Q j g)
    (hminS : ∀ j i, ((a-1)/n j+2)*(2*(w j+1)-1) ≤ M (cls j i).val)
    (hminQ : ∀ j g, 2*(2*(w j+1)-1) ≤ Q j g)
    (h₁ : ∀ j, (a+n j-1)*(2*(w j+1)-1)+(Smax j+2*Qmax j) ≤ ∑ g, Q j g)
    (h₂ : ∀ j, (a+n j-1)*(2*(w j+1)-1)+(2*Smax j+Qmax j) ≤ ∑ g, Q j g) :
    Nonempty (PurePlans98 d M Q w (fun i g => i ≠ g ∧ finRotate a i ≠ g)) := by
  classical
  -- Only the original Hall stage is needed here; slot capacities remain
  -- with the geometric terminal and do not enter packet existence.
  have hplan (j : J) : Nonempty (PhysicalPacketPlan96
      (fun i : {i : Fin a // d i = j} => M i.val) (Q j) (w j+1)
        (fun i g => i.val ≠ g ∧ finRotate a i.val ≠ g)) := by
    let own : Fin (n j) ↪ Fin a :=
      (cls j).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    obtain ⟨p⟩ := physical_hall_packet_plan96 (hn j) ha (hna j) (by omega : 0 < w j+1)
      own (fun i => M (cls j i).val) (Q j) (Smax j) (Qmax j)
      (hS j) (hQ j) (balance j) (hminS j) (hminQ j) (h₁ j) (h₂ j)
    let rel := classSourceRelabel96 d M (cls j)
    refine ⟨{
      Packet := p.Packet
      sz := p.sz
      dst := p.dst
      src := cls j ∘ p.src
      start := p.start
      addr := p.addr
      route := p.route.trans rel
      sizes := p.sizes
      address := p.address
      origin := ?_
      legal := ?_ }⟩
    · intro t k
      change cls j (p.route (p.addr ⟨t,k⟩)).1 = cls j (p.src t)
      rw [p.origin]
    · intro x
      exact p.legal x
  exact ⟨fun j => Classical.choice (hplan j)⟩

#print axioms pure_cyclic_plans_of_numeric101
end RectangularH3.EarlyTransport46
