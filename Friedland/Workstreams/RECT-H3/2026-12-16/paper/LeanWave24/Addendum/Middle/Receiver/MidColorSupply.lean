import MidColorArithmetic
import MidCropSupply

namespace RectangularH3.Packet.Color
open Duo
open Crop (cut cut_uncut uncut)
noncomputable section
variable {a b c d m p r : ℕ}

abbrev Code (d v g : ℕ) (target : ℕ → ℕ) :=
  { i : Fin d // target (min i.val v) = g }

theorem card_code (d v g : ℕ) (target : ℕ → ℕ) :
    Fintype.card (Code d v g target) = width d v g target := by
  classical
  rw [width, ← Mono.sum_total]
  change Fintype.card { i : Fin d // target (min i.val v) = g } = _
  rw [Fintype.card_subtype,Finset.card_filter]

theorem min_bound {target : ℕ → ℕ} {g o : ℕ}
    (hp : prefixOK d g o target = true) (v : Fin m) (k : Code d v.val g target) :
    o ≤ min k.val.val v.val := by
  by_contra! h
  have h' : min k.val.val v.val < min o d := lt_min h
    (lt_of_le_of_lt (min_le_left _ _) k.val.isLt)
  exact (bne_iff_ne.mp (Atlas.every_ok hp _ h')) k.property

theorem image_bound {target : ℕ → ℕ} {g o : ℕ} (hd : d<m)
    (hp : prefixOK d g o target = true) (v : Fin m) (k : Code d v.val g target) :
    o ≤ (Mask.other hd v k.val).val := by
  have hb := (min_bound hp v k).trans (min_le_left _ _)
  change o ≤ if k.val.val<v.val then k.val.val else k.val.val+1
  split
  · exact hb
  exact hb.trans (Nat.le_succ _)

structure Supply (L : Layout a r) (b c d : ℕ) (target : ℕ → Fin a) (j : Fin m → Fin r) : Prop where
  rows : ∀ g : Fin a, ∀ o : ℕ, prefixOK d g.val o (Fin.val ∘ target) = true →
    ∀ v : Fin (m-o), ∃ f : Fin (width d (v.val+o) g.val (Fin.val ∘ target)+1) ↪ Fin (m-o),
      ∀ i, ProductRow L b c g (j (cut o (f i))) (j (cut o v))

theorem supply {L : Layout a r} (j : Fin m → Fin r) (u : Fin p → Fin r)
    (hp : p ≤ b) (hj : Function.Injective (Sum.elim u j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (u l) = L.dest (j v))
    (hm : m = (b-p) + d) (hd : d<m)
    (he : ∀ v l, L.center (j l) = L.center (j v))
    (hl : StrictMono (L.level ∘ j)) (target : ℕ → Fin a)
    (hc : ∀ l, L.color (j l) = target l.val) : Supply L b c d target j := by
  constructor
  intro g o hpre v
  let vv := cut o v
  let N := Code d vv.val g.val (Fin.val ∘ target)
  have hcard : Fintype.card (Fin (width d (v.val+o) g.val (Fin.val ∘ target)+1)) =
      Fintype.card (Option N) := by
    simp only [Fintype.card_fin,Fintype.card_option,N,card_code]
    rfl
  let e := Fintype.equivOfCardEq hcard
  let f : Option N → Fin (m-o)
    | none => v
    | some k => uncut (Mask.other hd vv k.val) (image_bound hd hpre vv k)
  have fc (k : N) : cut o (f (some k)) = Mask.other hd vv k.val := cut_uncut _ _
  have fi : Function.Injective f := by
    rintro (_|i) (_|l) h
    · rfl
    · have hh : vv = Mask.other hd vv l.val := (congrArg (cut o) h).trans (fc l)
      exact absurd hh.symm (Mask.other_ne hd vv _)
    · have hh : Mask.other hd vv i.val = vv := (fc i).symm.trans (congrArg (cut o) h)
      exact absurd hh (Mask.other_ne hd vv _)
    have hh := (fc i).symm.trans ((congrArg (cut o) h).trans (fc l))
    exact congrArg some (Subtype.ext (Mask.other_inj hd vv hh))
  have hrow (i : Option N) : ProductRow L b c g (j (cut o (f i))) (j vv) := by
    rcases i with _|k
    · exact Allowed.ordinary _ _
    rw [fc]
    have h := Mask.chosen_row (L:=L) (c:=c) j u hp hj ho hf hu hm hd he hl target hc vv k.val
    have hh : target (min k.val.val vv.val) = g := Fin.ext k.property
    rwa [hh] at h
  exact ⟨⟨f ∘ e,fi.comp e.injective⟩,fun i => hrow (e i)⟩

end
#print axioms supply
end RectangularH3.Packet.Color
