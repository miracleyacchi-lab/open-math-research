import EarlyPureSlotLists98

/-! Occupied label lists ready for the receiver raw chart: exact source
indices, capacity, membership in evaluated labels, and third consistency. -/
namespace RectangularH3.EarlyTransport46

noncomputable section
variable {J I G : Type} [Fintype J] {d : I → J} {M : I → Nat}
  {Q : J → G → Nat} {w : J → Nat} {ok : I → G → Prop}
variable {R : Type} {e : Nat}

abbrev Occupied98 (g : G) (he : 0 < e) (z : Fin e) :=
  {u : PureTickets98 (Q:=Q) (w:=w) g // cyclicClassSlot96 he u = z}

abbrev occupiedLoad99 (g : G) (he : 0 < e) (z : Fin e) :=
  Fintype.card (Occupied98 (Q:=Q) (w:=w) g he z)

def occupiedTicket99 (g : G) (he : 0 < e) (z : Fin e) :
    Fin (occupiedLoad99 (Q:=Q) (w:=w) g he z) ≃ Occupied98 (Q:=Q) (w:=w) g he z :=
  (Fintype.equivFin _).symm

theorem pure_actual_slot_lists99 (plan : PurePlans98 d M Q w ok)
    (raw : (Σ i, Fin (M i)) ↪ R) (g : G) (he : 0 < e)
    (hs : ∀ j, 2*w j+1 ≤ e) (K : Nat)
    (hK : (∑ j, (w j+1)*((Q j g+e-1)/e)) ≤ K) :
    ∃ (part : ∀ z : Fin e, Fin (occupiedLoad99 (Q:=Q) (w:=w) g he z) ↪ R)
      (ev : (Σ z : Fin e, Fin (occupiedLoad99 (Q:=Q) (w:=w) g he z)) → R),
      (∀ z, occupiedLoad99 (Q:=Q) (w:=w) g he z ≤ K) ∧
      (∀ z k, part z k = rawSlotMiddle98 plan raw g ((occupiedTicket99 g he z k).val)) ∧
      (∀ z k, ev ⟨z,k⟩ = rawSlotEvaluation98 plan raw g ((occupiedTicket99 g he z k).val)) ∧
      (∀ z k, part z k ∈ Set.range ev) ∧
      ∀ u v, ev u = ev v → u.1 = v.1 := by
  let rawMid (z : Fin e) := fun k : Occupied98 (Q:=Q) (w:=w) g he z =>
    rawSlotMiddle98 plan raw g k.val
  let part (z : Fin e) := (occupiedTicket99 (Q:=Q) (w:=w) g he z).toEmbedding.trans
    ⟨rawMid z,pure_raw_middle_injective98 plan raw g he hs z⟩
  let ev (u : Σ z : Fin e, Fin (occupiedLoad99 (Q:=Q) (w:=w) g he z)) :=
    rawSlotEvaluation98 plan raw g ((occupiedTicket99 g he u.1 u.2).val)
  refine ⟨part,ev,fun z => (weighted_cyclic_capacity96 _ _ he z).trans hK,
      fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro z k
    obtain ⟨t,ht⟩ := pure_raw_middle_mem_eval98 plan raw g (occupiedTicket99 g he z k).val
    let zz := cyclicClassSlot96 he t
    let kk := (occupiedTicket99 (Q:=Q) (w:=w) g he zz).symm ⟨t,rfl⟩
    refine ⟨⟨zz,kk⟩,?_⟩
    change rawSlotEvaluation98 plan raw g ((occupiedTicket99 g he zz kk).val) = _
    rw [show occupiedTicket99 g he zz kk = ⟨t,rfl⟩ from Equiv.apply_symm_apply _ _]
    exact ht
  · intro u v h
    let ut := occupiedTicket99 (Q:=Q) (w:=w) g he u.1 u.2
    let vt := occupiedTicket99 (Q:=Q) (w:=w) g he v.1 v.2
    exact ut.property.symm.trans ((pure_raw_eval_consistent98 plan raw he ut.val vt.val h).trans vt.property)

#print axioms pure_actual_slot_lists99
end
end RectangularH3.EarlyTransport46
