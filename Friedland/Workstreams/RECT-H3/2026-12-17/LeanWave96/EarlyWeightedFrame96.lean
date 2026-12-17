import EarlyWeightedSlots96
import EarlyClassRoster96
import EarlyPhysicalPacketPlanCore96

/-! THIRD_GAP (2) using the exact same original positions for routes,
contiguous packets and weighted cyclic slot capacity. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def physicalPacketOffset96 {I G : Type} {S : I → Nat} {Q : G → Nat}
    {P : Nat} {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q P ok)
    (p : plan.Packet) (k : Fin (plan.sz p)) : Fin (Q (plan.dst p)) :=
  ⟨(plan.addr ⟨p,k⟩).2.val,
    (plan.address p k).1 ▸ (plan.addr ⟨p,k⟩).2.isLt⟩

theorem physical_weighted_frame96 {J I G : Type} [Fintype J]
    (d : I → J) (M : I → Nat) (Q : J → G → Nat)
    (ok : I → G → Prop) (w : J → Nat) (e K X : G → Nat) (he : ∀ g, 0 < e g)
    (plan : ∀ j : J,
      PhysicalPacketPlan96 (fun i : {i : I // d i = j} => M i.val) (Q j)
        (w j+1) (fun i g => ok i.val g))
    (hsize : ∀ j g, 2*w j+1 ≤ e g)
    (hK : ∀ g, (∑ j, (w j+1)*((Q j g+e g-1)/e g)) ≤ K g)
    (hX : ∀ g, X g ≤ ∑ j, w j * Q j g) :
    ∃ A : (Σ g : G, Σ j : J, Fin (Q j g)) ≃ (Σ i : I, Fin (M i)),
      (∀ u, d (A u).1 = u.2.1 ∧ ok (A u).1 u.1) ∧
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
  let route : ∀ j, ClassDest96 Q j ≃ ClassSource96 d M j := fun j => (plan j).route
  let A := classAllocation96 d M Q route
  obtain ⟨hA,_,hex⟩ := class_allocation_exact96 d M Q route ok (fun j => (plan j).legal)
  refine ⟨A,hA,hex,?_,?_,?_⟩
  · intro j p k
    rw [hex]
    have hh : (⟨(plan j).dst p,physicalPacketOffset96 (plan j) p k⟩ : ClassDest96 Q j) =
        (plan j).addr ⟨p,k⟩ := by
      generalize hU : (plan j).addr ⟨p,k⟩ = u
      have hu : u.1 = (plan j).dst p := by rw [← hU]; exact ((plan j).address p k).1
      rcases u with ⟨u,s⟩
      change u = (plan j).dst p at hu
      subst u
      congr 1
      apply Fin.ext
      exact congrArg (fun x : ClassDest96 Q j => x.2.val) hU
    change ((plan j).route ⟨(plan j).dst p,physicalPacketOffset96 (plan j) p k⟩).1.val = _
    rw [hh]
    exact congrArg Subtype.val ((plan j).origin p k)
  · intro j p
    let P := plan j
    let g := P.dst p
    have hbound : P.sz p ≤ e g := by
      rcases P.sizes p with h|h
      · omega
      · have h' := hsize j g
        omega
    have ha : P.start p + P.sz p ≤ Q j g ∨ P.sz p = 0 := by
      by_cases hp : 0 < P.sz p
      · let k : Fin (P.sz p) := ⟨P.sz p - 1,by omega⟩
        have hh := (physicalPacketOffset96 P p k).isLt
        change (P.addr ⟨p,k⟩).2.val < Q j g at hh
        rw [(P.address p k).2] at hh
        exact Or.inl (by dsimp [k] at hh; omega)
      · exact Or.inr (by omega)
    rcases ha with h|h
    · let f := consecutive_actual_slots96 (he g) hbound (P.start p) h
      have hEq (k : Fin (P.sz p)) : physicalPacketOffset96 P p k =
          (⟨P.start p + k.val,by have hk := k.isLt; omega⟩ : Fin (Q j g)) :=
        Fin.ext ((P.address p k).2)
      change Function.Injective (fun k => receiverSlot (he g) (physicalPacketOffset96 P p k))
      exact fun x y hp => f (by simpa only [hEq] using hp)
    · intro x y _
      have hlt : x.val < P.sz p := x.isLt
      omega
  · intro g
    let phys : (Σ j : J, Fin (Q j g)) ↪ (Σ i : I, Fin (M i)) :=
      (Function.Embedding.sigmaMk g).trans A.toEmbedding
    exact class_actual_capacity96 (fun j => Q j g) w phys (he g) (hK g) (hX g)

#print axioms physical_weighted_frame96
end RectangularH3.EarlyTransport46
