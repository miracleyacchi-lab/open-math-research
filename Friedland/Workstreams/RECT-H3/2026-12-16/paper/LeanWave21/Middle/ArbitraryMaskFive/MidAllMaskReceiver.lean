import MidAllMaskSupply
import MidSplitClipSlots
import MidMaskReceiver

/-! Arbitrary masks and arbitrary injective placement of each packet.
The numeric inverse identifies at most one row from each packet per slot. -/
namespace RectangularH3.Packet.AllMask
open Duo
noncomputable section
variable {a b c r e k m d q U V M D Q u v s p : ℕ}
  {g : Fin a} {j : Fin m → Fin r} {j' : Fin M → Fin r}
  {L : Layout a r} {G G' : Bool → Fin a}

abbrev Both (m M : ℕ) := Fin m ⊕ Fin M

def slots (hL : valid m e U V = true) (hR : valid M e u v = true) : Both m M → Fin e :=
  Sum.elim (SplitClip.locAux hL) (SplitClip.locAux hR)

def budget (d q D Q : ℕ) : Both m M → ℕ :=
  Sum.elim (fun i => width d q i.val false) (fun i => width D Q i.val true)

theorem shown (h : valid m e U V = true) (i : Fin m) (s : Bool) :
    load m d q U V (SplitClip.locAux h i).val s = width d q i.val s+1 := by
  have hi := (SplitClip.locData h i).2
  change digit V (digit U i.val) = i.val at hi
  change load m d q U V (digit U i.val) s = _
  simp only [load,hi,beq_self_eq_true,Bool.and_true]
  rw [if_pos (Nat.blt_eq.mpr i.isLt)]

theorem slot_inj (hL : valid m e U V = true) (hR : valid M e u v = true)
    {x y : Both m M} (hs : slots hL hR x = slots hL hR y) (hq : Mask.side x = Mask.side y) :
    x=y := by
  rcases x with x|x <;> rcases y with y|y
  · exact congrArg Sum.inl ((SplitClip.locAux hL).injective hs)
  · cases hq
  · cases hq
  exact congrArg Sum.inr ((SplitClip.locAux hR).injective hs)

theorem cap (hL : valid m e U V = true) (hR : valid M e u v = true)
    (hv : Atlas.every (fun z => Nat.ble (load m d q U V z false + load M D Q u v z true) k) e = true)
    (z : Fin e) :
    Packet.load (slots hL hR) (budget d q D Q) z ≤ k := by
  let I := {x : Both m M // slots hL hR x = z}
  let f : I → Bool := fun x => Mask.side x.val
  let C : Bool → ℕ := fun s => if s then load M D Q u v z.val true else load m d q U V z.val false
  have fi : Function.Injective f := fun x y eq => Subtype.ext
    (slot_inj hL hR (x.property.trans y.property.symm) eq)
  have fw (x : I) : budget d q D Q x.val+1 ≤ C (f x) := by
    rcases x with ⟨i|i,hi⟩
    · change SplitClip.locAux hL i=z at hi
      change width d q i.val false+1≤load m d q U V z.val false
      rw [←hi,shown hL]
    change SplitClip.locAux hR i=z at hi
    change width D Q i.val true+1≤load M D Q u v z.val true
    rw [←hi,shown hR]
  calc
    Packet.load (slots hL hR) (budget d q D Q) z ≤ ∑ x : I, C (f x) :=
      Finset.sum_le_sum (fun x _ => fw x)
    _ = ∑ i ∈ Finset.univ.image f, C i := (Finset.sum_image fi.injOn).symm
    _ ≤ ∑ i, C i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
    _ ≤ k := by
      simp only [Fintype.sum_bool,C,Bool.false_eq_true,if_false,if_true]
      rw [Nat.add_comm]
      exact Nat.ble_eq.mp (Atlas.every_ok hv z.val z.isLt)

theorem receive {o : Fin s → Fin r} {z : Fin p → Fin r}
    (hinj : Function.Injective (Sum.elim o (Sum.elim z (Sum.elim j j'))))
    (ho : ∀ i, L.owner (o i)=g) (hz : ∀ i l, L.owner (z l)=L.owner (z i))
    (hf : ∀ i, L.dest (z i)=g)
    (hs : Supply L b c d q G j) (hs' : Supply L b c D Q G' j')
    (hg : G false=g) (hg' : G' true=g)
    (hpos : 0<c) (hw : recv b c r s p m d q U V M D Q u v = true) :
    Nonempty (Placement L b c g) := by
  simp only [recv,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hw
  obtain ⟨ha,hb,hc,hr,hL,hR,hcap,hroom⟩ := hw
  choose f hf' using fun x : Fin m => hs.rows x false
  choose f' hg'₁ using fun x : Fin M => hs'.rows x true
  let B : Both m M → ℕ := budget d q D Q
  let F : ∀ x : Both m M, Fin (B x+1) ↪ Both m M
    | .inl x => ⟨Sum.inl ∘ f x,Sum.inl_injective.comp (f x).injective⟩
    | .inr x => ⟨Sum.inr ∘ f' x,Sum.inr_injective.comp (f' x).injective⟩
  have hprev (v l : Fin p) : Allowed L b c g (.inl (z l),.inl (z v)) := by
    have hx := Allowed.full (L:=L) (b:=b) (c:=c) (z v) (z l) (hz v l)
      ((hf l).trans (hf v).symm)
    rw [hf] at hx
    exact hx
  have capacities (z : Fin (c-s-p)) : Packet.load (slots hL hR) B z ≤ b-s :=
    cap hL hR hcap z
  refine overlay L g o z (Sum.elim j j') hinj ho hprev B (slots hL hR) F
    ?_ ?_ capacities hpos ha (by omega) (by omega) hr ?_
  · rintro (x|x) (y|y) h i i' hi
    · exact slot_inj hL hR h rfl
    · cases hi
    · cases hi
    exact slot_inj hL hR h rfl
  · rintro (x|x) i
    · have h := hf' x i
      rw [hg] at h
      exact h
    have h := hg'₁ x i
    rw [hg'] at h
    exact h
  have hsum : (∑ x : Both m M, B x) =
      Mono.total (fun i => width d q i false) m + Mono.total (fun i => width D Q i true) M := by
    simp only [B,budget,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact congrArg₂ (·+·) (Mono.sum_total (fun i => width d q i false) m)
      (Mono.sum_total (fun i => width D Q i true) M)
  rw [hsum]
  exact hroom

end
#print axioms receive
end RectangularH3.Packet.AllMask
