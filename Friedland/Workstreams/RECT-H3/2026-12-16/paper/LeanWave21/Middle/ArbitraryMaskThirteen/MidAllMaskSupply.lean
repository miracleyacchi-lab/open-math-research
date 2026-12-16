import MidAllMaskArithmetic
import MidSplitSupply
import MidMonoGate

namespace RectangularH3.Packet.AllMask
open Duo Mask Shift
noncomputable section
variable {a b c d m p r : ℕ}

abbrev Code (d q v : ℕ) (s : Bool) :=
  { i : Fin d // bit q (min i.val v) = s }

theorem count_code (d q v : ℕ) (s : Bool) :
    Fintype.card (Code d q v s) = width d q v s := by
  classical
  rw [width, ← Mono.sum_total]
  change Fintype.card { i : Fin d // bit q (min i.val v) = s } = _
  rw [Fintype.card_subtype,Finset.card_filter]


structure Supply (L : Layout a r) (b c d q : ℕ) (g : Bool → Fin a) (j : Fin m → Fin r) : Prop where
  rows : ∀ (v : Fin m) (s : Bool), ∃ f : Fin (width d q v.val s+1) ↪ Fin m,
    ∀ i, ProductRow L b c (g s) (j (f i)) (j v)

theorem supply {L : Layout a r} (j : Fin m → Fin r) (u : Fin p → Fin r)
    (hp : p ≤ b) (hj : Function.Injective (Sum.elim u j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (u l) = L.dest (j v))
    (hm : m = (b-p) + d) (hd : d<m)
    (he : ∀ v l, L.center (j l) = L.center (j v))
    (hl : StrictMono (L.level ∘ j)) (g : Bool → Fin a) (q : ℕ)
    (hc : ∀ l, L.color (j l) = g (bit q l.val)) :
    Supply L b c d q g j := by
  constructor
  intro v s
  let N := Code d q v.val s
  let e : Fin (width d q v.val s+1) ≃ Option N :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin,Fintype.card_option,N,count_code])
  let f : Option N → Fin m
    | none => v
    | some k => other hd v k.val
  have fi : Function.Injective f := by
    rintro (_|i) (_|j) h
    · rfl
    · exact absurd h.symm (other_ne hd v _)
    · exact absurd h (other_ne hd v _)
    exact congrArg some (Subtype.ext (other_inj hd v h))
  have hrow (i : Option N) : ProductRow L b c (g s) (j (f i)) (j v) := by
    rcases i with _|k
    · exact Allowed.ordinary _ _
    have h := chosen_row (L:=L) (c:=c) j u hp hj ho hf hu hm hd he hl
      (fun z => g (bit q z)) hc v k.val
    rw [k.property] at h
    exact h
  exact ⟨⟨f ∘ e,fi.comp e.injective⟩,fun i => hrow (e i)⟩

end
#print axioms supply
end RectangularH3.Packet.AllMask
