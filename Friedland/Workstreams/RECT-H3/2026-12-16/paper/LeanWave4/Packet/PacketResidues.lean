import PacketOverlay

/-!
# Balanced residue packets and slot assignment

Label j goes into packet j mod q and slot j / q. Every packet has
at least d+1 labels; every slot gets at most q evaluations. The construction
requires no divisibility by q and has no even/odd side conditions.
-/
namespace RectangularH3.Packet

noncomputable section

variable {m e k d q : ℕ}

def region (q : ℕ) (v : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => i.val % q = v.val % q)

theorem region_size (hq : 0 < q) (hn : q*(d+1) ≤ m) (v : Fin m) :
    d < (region q v).card := by
  have hb (i : Fin (d+1)) : v.val % q + q*i.val < m := by
    have hh := Nat.mul_le_mul_left q i.isLt
    rw [Nat.mul_succ] at hh
    have hr := Nat.mod_lt v.val hq
    omega
  let f : Fin (d+1) → Fin m := fun i => ⟨_,hb i⟩
  have hf (i : Fin (d+1)) : f i ∈ region q v := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (v.val % q + q*i.val) % q = v.val % q
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have hi : Function.Injective f := by
    intro i j hij
    have he := congrArg Fin.val hij
    change v.val % q + q*i.val = v.val % q + q*j.val at he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he))
  have hh := Fintype.card_le_of_injective
    (fun i => (⟨f i,hf i⟩ : ↥(region q v)))
    (fun _ _ h => hi (congrArg Subtype.val h))
  rw [Fintype.card_coe,Fintype.card_fin] at hh
  exact hh

def slotOf (hq : 0 < q) (he : m ≤ e*q) (v : Fin m) : Fin e :=
  ⟨v.val/q,(Nat.div_lt_iff_lt_mul hq).mpr (v.isLt.trans_le he)⟩

theorem same_slot (hq : 0 < q) (he : m ≤ e*q) (v w : Fin m)
    (h : slotOf hq he v = slotOf hq he w) (h' : v.val % q = w.val % q) : v = w := by
  have he' : v.val/q = w.val/q := congrArg Fin.val h
  apply Fin.ext
  calc
    v.val = v.val % q + q*(v.val/q) := (Nat.mod_add_div _ _).symm
    _ = w.val % q + q*(w.val/q) := by rw [h',he']
    _ = w.val := Nat.mod_add_div _ _

theorem residue_load (hq : 0 < q) (he : m ≤ e*q) (hk : q*(d+1) ≤ k) (t : Fin e) :
    load (slotOf hq he) (fun _ => d) t ≤ k := by
  let I := {v : Fin m // slotOf hq he v = t}
  let f : I → Fin q := fun v => ⟨v.val.val % q,Nat.mod_lt _ hq⟩
  have hi : Function.Injective f := by
    intro v w h
    exact Subtype.ext (same_slot hq he _ _ (v.property.trans w.property.symm) (congrArg Fin.val h))
  have hh : Fintype.card I ≤ q := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi
  simpa only [load,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    (Nat.mul_le_mul_right (d+1) hh).trans hk

end

#print axioms region_size
#print axioms residue_load

end RectangularH3.Packet
