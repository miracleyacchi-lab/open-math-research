import EarlyHallPacketPlan96
import EarlyPhysicalMulticlass96
import EarlyWeightedFrame96

/-! THIRD_GAP §2: close the combinatorial frame from the numeric
sender/receiver inequalities (1) and weighted capacity conditions (2). -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- A single frame, with no assumed routes, packets, class relabelings
other than the given roster enumeration, or slot assignments. -/
theorem third_gap_numeric_frame96 {a : Nat} {J I : Type} [Fintype J]
    (ha : 8 ≤ a) (label : I ↪ Fin a) (d : I → J) (M : I → Nat) (Q : J → Fin a → Nat)
    (n w Smax Qmax : J → Nat) (cls : ∀ j, Fin (n j) ≃ {i : I // d i = j})
    (hn : ∀ j, 4 ≤ n j) (hna : ∀ j, n j ≤ a)
    (hS : ∀ j i, M (cls j i).val ≤ Smax j) (hQ : ∀ j g, Q j g ≤ Qmax j)
    (balance : ∀ j, (∑ i, M (cls j i).val) = ∑ g, Q j g)
    (hminS : ∀ j i, ((a-1)/n j+2)*(2*(w j+1)-1) ≤ M (cls j i).val)
    (hminQ : ∀ j g, 2*(2*(w j+1)-1) ≤ Q j g)
    (h₁ : ∀ j, (a+n j-1)*(2*(w j+1)-1)+(Smax j+2*Qmax j) ≤ ∑ g, Q j g)
    (h₂ : ∀ j, (a+n j-1)*(2*(w j+1)-1)+(2*Smax j+Qmax j) ≤ ∑ g, Q j g)
    (e K X : Fin a → Nat) (he : ∀ g, 0 < e g)
    (hsize : ∀ j g, 2*w j+1 ≤ e g)
    (hK : ∀ g, (∑ j, (w j+1)*((Q j g+e g-1)/e g)) ≤ K g)
    (hX : ∀ g, X g ≤ ∑ j, w j * Q j g) :
    ∃ (plan : ∀ j : J,
      PhysicalPacketPlan96 (fun i : {i : I // d i = j} => M i.val) (Q j)
        (w j+1) (fun i g => label i.val ≠ g ∧ finRotate a (label i.val) ≠ g))
      (A : (Σ g : Fin a, Σ j : J, Fin (Q j g)) ≃ (Σ i : I, Fin (M i))),
      (∀ u, d (A u).1 = u.2.1 ∧ label (A u).1 ≠ u.1 ∧ finRotate a (label (A u).1) ≠ u.1) ∧
      (∀ j g k, A ⟨g,j,k⟩ = ⟨((plan j).route ⟨g,k⟩).1.1,((plan j).route ⟨g,k⟩).2⟩) ∧
      (∀ j p k, (A ⟨(plan j).dst p,j,physicalPacketOffset96 (plan j) p k⟩).1 = ((plan j).src p).val) ∧
      (∀ j p, Function.Injective (fun k : Fin ((plan j).sz p) =>
        receiverSlot (he ((plan j).dst p)) (physicalPacketOffset96 (plan j) p k))) ∧
      ∀ g,
        (∀ z : Fin (e g), Nonempty ({u : cyclicClassUnits96 (fun j => Q j g) (fun j => w j+1) //
          cyclicClassSlot96 (he g) u = z} ↪ Fin (K g))) ∧
        Nonempty (Fin (X g) ↪ cyclicClassUnits96 (fun j => Q j g) w) ∧
        Function.Injective (fun u : cyclicClassUnits96 (fun j => Q j g) (fun j => w j+1) =>
          (A ⟨g,u.1,u.2.1⟩,u.1,u.2.2.val)) := by
  classical
  let ok (i : I) (g : Fin a) : Prop := label i ≠ g ∧ finRotate a (label i) ≠ g
  have existsPlan (j : J) : Nonempty (PhysicalPacketPlan96
      (fun i : {i : I // d i = j} => M i.val) (Q j) (w j+1) (fun i g => ok i.val g)) := by
    let own : Fin (n j) ↪ Fin a :=
      ((cls j).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩).trans label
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
  let plan := fun j => Classical.choice (existsPlan j)
  obtain ⟨A,hA,hpos,hsrc,hpacket,hcap⟩ :=
    physical_weighted_frame96 d M Q ok w e K X he plan hsize hK hX
  exact ⟨plan,A,hA,hpos,hsrc,hpacket,hcap⟩

#print axioms third_gap_numeric_frame96
end RectangularH3.EarlyTransport46
