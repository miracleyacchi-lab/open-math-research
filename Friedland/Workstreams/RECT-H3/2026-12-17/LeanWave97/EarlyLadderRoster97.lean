import EarlyPhysicalPacketPlanCore96

/-! The geometric packet label embedding is induced by the same paid/Hall
route, not chosen anew on the donor. -/
namespace RectangularH3.EarlyTransport46

variable {I G : Type} {S : I → Nat} {Q : G → Nat} {P : Nat} {ok : I → G → Prop}

def routedPacketLabel97 (plan : PhysicalPacketPlan96 S Q P ok)
    (u : Σ p, Fin (plan.sz p)) : Σ i : I, Fin (S i) :=
  plan.route (plan.addr u)

theorem routed_packet_label_injective97 (plan : PhysicalPacketPlan96 S Q P ok) :
    Function.Injective (routedPacketLabel97 plan) :=
  plan.route.injective.comp plan.addr.injective

private theorem sigma_fin_value_ext97 {U : Type} {N : U → Nat}
    (x y : Σ u, Fin (N u)) (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  change a = b at h1
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext h2)

def donorPacketCat97 (plan : PhysicalPacketPlan96 S Q P ok) (p : plan.Packet) :
    Fin (plan.sz p) ↪ Fin (S (plan.src p)) where
  toFun k := ⟨(routedPacketLabel97 plan ⟨p,k⟩).2.val,
    plan.origin p k ▸ (routedPacketLabel97 plan ⟨p,k⟩).2.isLt⟩
  inj' i j hij := by
    have hi := (plan.origin p i).trans (plan.origin p j).symm
    have h := routed_packet_label_injective97 plan (sigma_fin_value_ext97 _ _ hi (congrArg Fin.val hij))
    exact Fin.ext (congrArg (fun u : Σ p, Fin (plan.sz p) => u.2.val) h)

theorem donor_packet_cat_marks97 (plan : PhysicalPacketPlan96 S Q P ok)
    (p : plan.Packet) (k : Fin (plan.sz p)) :
    routedPacketLabel97 plan ⟨p,k⟩ = ⟨plan.src p,donorPacketCat97 plan p k⟩ :=
  sigma_fin_value_ext97 _ _ (plan.origin p k) rfl

theorem disjoint_original_packets97 (plan : PhysicalPacketPlan96 S Q P ok)
    {p q : plan.Packet} (hpq : p ≠ q) (i : Fin (plan.sz p)) (j : Fin (plan.sz q)) :
    (⟨plan.src p,donorPacketCat97 plan p i⟩ : Σ i, Fin (S i)) ≠
      ⟨plan.src q,donorPacketCat97 plan q j⟩ := by
  rw [← donor_packet_cat_marks97,← donor_packet_cat_marks97]
  intro h
  exact hpq (congrArg Sigma.fst (routed_packet_label_injective97 plan h))

#print axioms disjoint_original_packets97
end RectangularH3.EarlyTransport46
