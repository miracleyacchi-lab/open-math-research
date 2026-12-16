import MidSplitClipSlots
import MidSplitReceiver
import MidMonoGate

namespace RectangularH3.Packet.SplitClip
open Mask Duo
noncomputable section
variable {a b c r e k m h t d M H T D n y s p u v : ℕ}
  {g : Fin a} {j : Fin m → Fin r} {j' : Fin M → Fin r}
  {w : Fin n → Fin r} {L : Layout a r} {G G' : Bool → Fin a}

theorem receive {o : Fin s → Fin r} {z : Fin p → Fin r}
    (hinj : Function.Injective (Sum.elim o (Sum.elim z (Sum.elim (Sum.elim j j') w))))
    (ho : ∀ i, L.owner (o i)=g) (hz : ∀ i l, L.owner (z l)=L.owner (z i))
    (hf : ∀ i, L.dest (z i)=g)
    (hs : Supply L b c h t d G j) (hs' : Supply L b c H T D G' j')
    (hg : G false=g) (hg' : G' true=g)
    (hm : ∀ v, ∃ f : Fin (y+1) ↪ Fin n, ∀ i, ProductRow L b c g (w (f i)) (w v))
    (hd : h+t≤d) (ht : h+t≤m) (hT : H+T≤M)
    (hpos : 0<c) (hw : localWindow b c r s p m h t d M H T D n y u v = true) :
    Nonempty (Placement L b c g) := by
  simp only [localWindow,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hw
  obtain ⟨ha,hb,hc,hr,he,hE,hk,hl,hroom⟩ := hw
  have hH : H≤M := by omega
  choose f hf' using Mask.pick hs hs' hg hg'
  choose fm hfm using hm
  let R : Pair m M ⊕ Fin n → ℕ := weight (b-s) (c-s-p) h t d H T D y u v
  let A : Pair m M ⊕ Fin n → Fin (c-s-p) := bothLoc ht he hH hE hl
  let F : ∀ x : Pair m M ⊕ Fin n, Fin (raw h t d H T D y x+1) ↪ Pair m M ⊕ Fin n
    | .inl x => ⟨Sum.inl ∘ f x, Sum.inl_injective.comp (f x).injective⟩
    | .inr x => ⟨Sum.inr ∘ fm x, Sum.inr_injective.comp (fm x).injective⟩
  have hR (x : Pair m M ⊕ Fin n) : R x+1 ≤ raw h t d H T D y x+1 :=
    Nat.succ_le_succ (point (D:=D) (y:=y) hk hd ht he hT hH hE hl x).2
  let Q (x : Pair m M ⊕ Fin n) : Fin (R x+1) ↪ Pair m M ⊕ Fin n :=
    ⟨fun i => F x (i.castLE (hR x)),fun _ _ hh =>
      Fin.ext (congrArg (fun z : Fin (raw h t d H T D y x+1) => z.val) ((F x).injective hh))⟩
  have hprev (v l : Fin p) : Allowed L b c g (.inl (z l),.inl (z v)) := by
    have hx := Allowed.full (L:=L) (b:=b) (c:=c) (z v) (z l) (hz v l)
      ((hf l).trans (hf v).symm)
    rw [hf] at hx
    exact hx
  have hcap : ∀ z, load A R z ≤ b-s := SplitClip.load_bound (D:=D) (y:=y) hk hd ht he hT hH hE hl
  refine overlay L g o z (Sum.elim (Sum.elim j j') w) hinj ho hprev
    R A Q ?_ ?_ hcap hpos ha (by omega) (by omega) hr ?_
  · intro x x' hx i i' hh
    change F x (i.castLE (hR x))=F x' (i'.castLE (hR x')) at hh
    have hsame : way x = way x' := by
      rcases x with x|x <;> rcases x' with x'|x'
      · have hin := Sum.inl.inj hh
        have hside := (hf' x _).1.symm.trans
          ((congrArg Mask.side hin).trans (hf' x' _).1)
        rcases x with x|x <;> rcases x' with x'|x'
        · rfl
        · cases hside
        · cases hside
        · rfl
      · cases hh
      · cases hh
      rfl
    exact way_inj_at ht he hH hE hl hx hsame
  · intro x i
    rcases x with x|x
    · exact (hf' x (i.castLE (hR (.inl x)))).2
    exact hfm x (i.castLE (hR (.inr x)))
  simp only [R,weight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Mono.sum_total]
  exact hroom
end
#print axioms receive
end RectangularH3.Packet.SplitClip
