import MidAllMaskClipCapacity

/-! Both actual masked row injections are shortened, never replaced by
an abstract derivative count. Every reserved evaluation retains at least one
actual product row. The common placement uses no abstract count. -/
namespace RectangularH3.Packet.AllMaskClip
open AllMask
open Duo
noncomputable section
variable {a b c r m d q U V M D Q u v s p : ℕ}
  {g : Fin a} {j : Fin m → Fin r} {j' : Fin M → Fin r}
  {L : Layout a r} {G G' : Bool → Fin a}

theorem receive {o : Fin s → Fin r} {z : Fin p → Fin r}
    (hinj : Function.Injective (Sum.elim o (Sum.elim z (Sum.elim j j'))))
    (ho : ∀ i, L.owner (o i)=g) (hz : ∀ i l, L.owner (z l)=L.owner (z i))
    (hf : ∀ i, L.dest (z i)=g)
    (hs : Supply L b c d q G j) (hs' : Supply L b c D Q G' j')
    (hg : G false=g) (hg' : G' true=g)
    (hpos : 0<c) (hw : recv b c r s p m d q U V M D Q u v = true) :
    Nonempty (Placement L b c g) := by
  simp only [recv,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hw
  obtain ⟨ha,hb,hc,hr,hk,hL,hR,hroom⟩ := hw
  choose f hf' using fun x : Fin m => hs.rows x false
  choose f' hg'₁ using fun x : Fin M => hs'.rows x true
  let B : Both m M → ℕ := budget d q D Q
  let W : Both m M → ℕ := weight (b-s) d q U V D Q u v
  let F : ∀ x : Both m M, Fin (B x+1) ↪ Both m M
    | .inl x => ⟨Sum.inl ∘ f x,Sum.inl_injective.comp (f x).injective⟩
    | .inr x => ⟨Sum.inr ∘ f' x,Sum.inr_injective.comp (f' x).injective⟩
  have pick_bound (x) : W x+1 ≤ B x+1 :=
    Nat.succ_le_succ (clipped (d:=d) (q:=q) (D:=D) (Q:=Q) hk hL hR x).2
  let R (x : Both m M) : Fin (W x+1) ↪ Both m M :=
    ⟨fun i => F x (i.castLE (pick_bound x)),fun _ _ he =>
      Fin.ext (congrArg (fun i : Fin (B x+1) => i.val) ((F x).injective he))⟩
  have hprev (v l : Fin p) : Allowed L b c g (.inl (z l),.inl (z v)) := by
    have hx := Allowed.full (L:=L) (b:=b) (c:=c) (z v) (z l) (hz v l)
      ((hf l).trans (hf v).symm)
    rw [hf] at hx
    exact hx
  refine overlay L g o z (Sum.elim j j') hinj ho hprev W (slots hL hR) R
    ?_ ?_ (capacity (d:=d) (q:=q) (D:=D) (Q:=Q) hk hL hR)
    hpos ha (by omega) (by omega) hr ?_
  · rintro (x|x) (y|y) h i i' hi
    · exact slot_inj hL hR h rfl
    · have he : Sum.inl (f x (i.castLE (pick_bound (.inl x)))) =
        (Sum.inr (f' y (i'.castLE (pick_bound (.inr y)))) : Both m M) := hi
      cases he
    · have he : Sum.inr (f' x (i.castLE (pick_bound (.inr x)))) =
        (Sum.inl (f y (i'.castLE (pick_bound (.inl y)))) : Both m M) := hi
      cases he
    exact slot_inj hL hR h rfl
  · rintro (x|x) i
    · have h := hf' x (i.castLE (pick_bound (.inl x)))
      rw [hg] at h
      exact h
    have h := hg'₁ x (i.castLE (pick_bound (.inr x)))
    rw [hg'] at h
    exact h
  have hsum : (∑ x : Both m M, W x) =
      Mono.total (leftCredit (b-s) m d q U V M D Q u v) m +
      Mono.total (rightCredit (b-s) m d q U V M D Q u v) M := by
    simp only [W,weight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact congrArg₂ (·+·)
      (Mono.sum_total (leftCredit (b-s) m d q U V M D Q u v) m)
      (Mono.sum_total (rightCredit (b-s) m d q U V M D Q u v) M)
  rw [hsum]
  exact hroom

end
#print axioms receive
end RectangularH3.Packet.AllMaskClip
