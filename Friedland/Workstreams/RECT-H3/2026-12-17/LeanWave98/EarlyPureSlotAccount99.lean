import EarlyPureSlotPart99

/-! The slot-load identity is computed on actual occupied labels;
the ordinary reserve is exactly the image of physical evaluation positions. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
noncomputable section
variable {J I G R : Type} [Fintype J]
variable {d : I → J} {M : I → Nat} {Q : J → G → Nat} {w : J → Nat} {ok : I → G → Prop}
variable {e : Nat}

def rawReceiverLabel99 (plan : PurePlans98 d M Q w ok) (raw : (Σ i, Fin (M i)) ↪ R)
    (g : G) : (Σ j : J, Fin (Q j g)) ↪ R :=
  ((Function.Embedding.sigmaMk g).trans
    (classAllocation96 d M Q (fun j => (plan j).route)).toEmbedding).trans raw

def receiverReserved99 (plan : PurePlans98 d M Q w ok) (raw : (Σ i, Fin (M i)) ↪ R)
    (g : G) : Finset R := Finset.univ.map (rawReceiverLabel99 plan raw g)

theorem receiver_reserved_exact99 (plan : PurePlans98 d M Q w ok) (raw : (Σ i, Fin (M i)) ↪ R)
    (g : G) :
    (↑(receiverReserved99 plan raw g) : Set R) = Set.range (rawSlotEvaluation98 plan raw g) := by
  ext z
  simp only [receiverReserved99,Finset.coe_map,Finset.coe_univ,Set.image_univ]
  constructor
  · rintro ⟨⟨j,k⟩,rfl⟩
    exact ⟨⟨j,k,0⟩,rfl⟩
  · rintro ⟨⟨j,k,l⟩,rfl⟩
    exact ⟨⟨j,k⟩,rfl⟩

theorem occupied_load_account99 (plan : PurePlans98 d M Q w ok) (raw : (Σ i, Fin (M i)) ↪ R)
    (g : G) (he : 0 < e) :
    (∑ z : Fin e, occupiedLoad99 (Q:=Q) (w:=w) g he z) =
      (receiverReserved99 plan raw g).card + ∑ j, w j * Q j g := by
  let E : (Σ z : Fin e, Occupied98 (Q:=Q) (w:=w) g he z) ≃
      PureTickets98 (Q:=Q) (w:=w) g :=
    ⟨fun u => u.2.val,fun u => ⟨cyclicClassSlot96 he u,⟨u,rfl⟩⟩,
      by rintro ⟨z,u,h⟩; subst z; rfl,fun _ => rfl⟩
  have h := Fintype.card_congr E
  change Fintype.card (Σ z : Fin e, Occupied98 (Q:=Q) (w:=w) g he z) =
    Fintype.card (cyclicClassUnits96 (fun j => Q j g) (fun j => w j+1)) at h
  rw [Fintype.card_sigma,weighted_ticket_total96] at h
  unfold receiverReserved99
  rw [Finset.card_map,Finset.card_univ,Fintype.card_sigma,h,← Finset.sum_add_distrib]
  simp only [add_mul,one_mul,Fintype.card_fin,add_comm]

#print axioms occupied_load_account99
end
end RectangularH3.EarlyTransport46
