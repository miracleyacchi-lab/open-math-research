import MidAllMaskSupply
import MidCropArithmetic

/-! A colour not used before offset has no selected crossed rows incident
on the removed labels.  Both ends of every retained selected row lie in
the same cropped support.  The ordinary row is retained only for that
cropped support; all other labels are free for the overlay completion. -/
namespace RectangularH3.Packet.Crop
open AllMask Duo
noncomputable section
variable {a b c d m p r : ℕ}

def cut (o : ℕ) (i : Fin (m-o)) : Fin m :=
  ⟨i.val+o,by have := i.isLt;omega⟩

theorem cut_inj (o : ℕ) : Function.Injective (@cut m o) := by
  intro x y h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

def uncut {o : ℕ} (x : Fin m) (h : o≤x.val) : Fin (m-o) :=
  ⟨x.val-o,by have := x.isLt;omega⟩

theorem cut_uncut {o : ℕ} (x : Fin m) (h : o≤x.val) : cut o (uncut x h)=x := by
  exact Fin.ext (Nat.sub_add_cancel h)

theorem min_bound {q o : ℕ} {s : Bool} (hp : prefixOK m d q o s = true)
    (v : Fin m) (k : Code d q v.val s) : o ≤ min k.val.val v.val := by
  by_contra! h
  have h' : min k.val.val v.val < min o d := lt_min h
    (lt_of_le_of_lt (min_le_left _ _) k.val.isLt)
  have hb := Atlas.every_ok (Bool.and_eq_true_iff.mp hp).2 _ h'
  exact (bne_iff_ne.mp hb) k.property

theorem image_bound {q o : ℕ} {s : Bool} (hd : d<m)
    (hp : prefixOK m d q o s = true) (v : Fin m) (k : Code d q v.val s) :
    o ≤ (Mask.other hd v k.val).val := by
  have hb := min_bound hp v k
  change o ≤ if k.val.val<v.val then k.val.val else k.val.val+1
  split
  · exact hb.trans (min_le_left _ _)
  exact hb.trans ((min_le_left _ _).trans (Nat.le_succ _))

structure Supply (L : Layout a r) (b c d q : ℕ) (g : Bool → Fin a) (j : Fin m → Fin r) : Prop where
  rows : ∀ (s : Bool) (o : ℕ), prefixOK m d q o s = true →
    ∀ v : Fin (m-o), ∃ f : Fin (width d q (v.val+o) s+1) ↪ Fin (m-o),
      ∀ i, ProductRow L b c (g s) (j (cut o (f i))) (j (cut o v))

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
  intro s o hpre v
  let vv := cut o v
  let N := Code d q vv.val s
  have hcard : Fintype.card (Fin (width d q (v.val+o) s+1)) = Fintype.card (Option N) := by
    simp only [Fintype.card_fin,Fintype.card_option,N,count_code]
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
  have hrow (i : Option N) : ProductRow L b c (g s) (j (cut o (f i))) (j vv) := by
    rcases i with _|k
    · exact Allowed.ordinary _ _
    rw [fc]
    have h := Mask.chosen_row (L:=L) (c:=c) j u hp hj ho hf hu hm hd he hl
      (fun z => g (bit q z)) hc vv k.val
    rw [k.property] at h
    exact h
  exact ⟨⟨f ∘ e,fi.comp e.injective⟩,fun i => hrow (e i)⟩

end
#print axioms supply
end RectangularH3.Packet.Crop
