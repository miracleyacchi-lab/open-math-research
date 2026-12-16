import TopExceptionalLayout
import FifthGapThreeComplete
import TernaryTangent
import BinaryScope4_6
import GF3Data4_7_14
import GF3Data4_8_15
import GF3Data4_9_16
import GF3Data4_10_17
import GF3Data4_11_18
import GF3Data4_12_19
import GF3Data4_13_20
import GF3Data4_14_21


namespace RectangularH3.OneSided.Many.TailActual.TopExceptional
open TailPlus (Wide)
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

abbrev TS (n : ℕ) := Fin (M n-1)

def ord : Q n → Bucket (M n) := TailPlus.Top.ordinary

def tag : Labels (Wide (M n) n (TS n)) (M n) → Bucket (M n) :=
  Sum.elim (Sum.elim Prod.fst ord) (fun _ => .inr (last n))

def spare (hn : 0<n) (p : Q n) : Q n :=
  if p=firstCopy n then extraCopy n hn else firstCopy n

def alt (hn : 0<n) (p : Q n) : Q n :=
  if p=firstCopy n then firstCopy n else extraCopy n hn

theorem first_pal (hn : 0<n) : palette n hn (firstCopy n)=last n := first_palette hn (last n)

theorem spare_pal (hn : 0<n) (p : Q n) : palette n hn (spare hn p)=last n := by
  unfold spare
  split <;> first | exact extra_palette hn | exact first_pal hn

theorem alt_pal (hn : 0<n) (p : Q n) : palette n hn (alt hn p)=last n := by
  unfold alt
  split <;> first | exact extra_palette hn | exact first_pal hn

theorem spare_ne (hn : 0<n) (p : Q n) : spare hn p ≠ p := by
  unfold spare
  split
  · rename_i e; subst p; exact (copies hn).symm
  · rename_i e; exact Ne.symm e

theorem alt_ne_spare (hn : 0<n) (p : Q n) : alt hn p ≠ spare hn p := by
  by_cases h : p=firstCopy n <;> simp [alt,spare,h,copies hn,(copies hn).symm]

def stepColor (hn : 0<n) (p : Q n) (t : TS n) : Fin (M n) :=
  palette n hn p + TailPlus.Top.step t

theorem stepColor_inj (hn : 0<n) (p : Q n) : Function.Injective (stepColor hn p) := by
  intro u v e
  have h := congrArg Fin.val (add_left_cancel e)
  change u.val+1=v.val+1 at h
  exact Fin.ext (by omega)

theorem stepColor_ne (hn : 0<n) (p : Q n) (t : TS n) : stepColor hn p t ≠ palette n hn p := by
  intro e
  have h : TailPlus.Top.step t=0 :=
    add_left_cancel (a:=palette n hn p) (by simpa [stepColor] using e)
  have hv := congrArg Fin.val h
  change t.val+1=0 at hv
  omega

def toTail (hn : 0<n) (p : Q n) (d : Fin (M n)) : Q n :=
  if d=last n then alt hn p else TailPlus.Top.idx d

theorem toTail_pal (hn : 0<n) (p : Q n) (d : Fin (M n)) :
    palette n hn (toTail hn p d)=d := by
  unfold toTail
  split
  · rename_i e; rw [alt_pal,e]
  · exact first_palette hn d

theorem toTail_ne_spare (hn : 0<n) (p : Q n) (d : Fin (M n)) : toTail hn p d ≠ spare hn p := by
  by_cases h : d=last n
  · simpa [toTail,h] using alt_ne_spare hn p
  intro e
  have he := congrArg (palette n hn) e
  rw [toTail_pal,spare_pal] at he
  exact h he

def ordRoute (hn : 0<n) (p : Q n) : Route (ord p) (grp hn) tag where
  owner := .inr p
  extra := some (.inr p)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  core := ⟨core (ord p) (spare hn p),core_inj hn _ _ (spare_pal hn p)⟩
  coreColors := core_colour hn _ _ (spare_pal hn p)
  coreReceivers := core_no_recv _ _
  donorSafe := fun r e => spare_ne hn p (core_tail _ _ _ r e)
  send := ⟨fun t => .inr (toTail hn p (stepColor hn p t)),by
    intro u v he
    have h := congrArg (palette n hn) (Sum.inr.inj he)
    rw [toTail_pal,toTail_pal] at h
    exact stepColor_inj hn p h⟩
  color := ⟨stepColor hn p,stepColor_inj hn p⟩
  colors := fun t => toTail_pal hn p (stepColor hn p t)
  extraMarked := fun _ => rfl
  ownerSafe := fun t e => stepColor_ne hn p t ((toTail_pal hn p _).symm.trans
    (congrArg (palette n hn) (Sum.inr.inj e)))
  sendRecv := fun _ _ => by simp
  sendDonor := fun t r e => toTail_ne_spare hn p _ ((core_tail _ _ _ r e.symm).symm)

def depOwner (hn : 0<n) : Wide (M n) n (TS n) :=
  .inl (ordinaryAt ⟨2*n-1,by omega⟩)

theorem core_no_dep_owner (hn : 0<n) (r : Fin (M n) × Fin n) :
    core (.inr (last n)) (firstCopy n) r ≠ depOwner hn := by
  intro he
  unfold core at he
  dsimp only at he
  split at he
  · rename_i hr
    split at he
    · rename_i hd
      have hv := congrArg (grp hn) he
      change group (ordinaryAt ⟨r.1.val,hd⟩)=group (ordinaryAt ⟨2*n-1,by omega⟩) at hv
      rw [ordinary_colour,ordinary_colour] at hv
      have hcol : rot r.2 (last n) = r.1 := by
        rw [Sum.inr.inj hr,Equiv.apply_symm_apply]
      exact last_rot_ne_previous hn r.2 (hcol.trans hv)
    · simp [depOwner] at he
  · simp [depOwner,ordinaryAt] at he

def depRoute (hn : 0<n) : Route (.inr (last n)) (grp hn) tag where
  owner := depOwner hn
  extra := none
  extraKind := Or.inr rfl
  extraPair := rfl
  recvSafe := fun _ => by simp [depOwner,ordinaryAt]
  core := ⟨core (.inr (last n)) (firstCopy n),core_inj hn _ _ (first_pal hn)⟩
  coreColors := core_colour hn _ _ (first_pal hn)
  coreReceivers := core_no_recv _ _
  donorSafe := core_no_dep_owner hn
  send := ⟨fun t => .inr (TailPlus.Top.idx (TailPlus.Top.low t)),by
    intro u v he
    have h := congrArg (palette n hn) (Sum.inr.inj he)
    rw [first_palette,first_palette] at h
    exact Fin.ext (congrArg (fun z : Fin (M n) => z.val) h)⟩
  color := ⟨TailPlus.Top.low,fun _ _ h => Fin.ext (congrArg (fun z : Fin (M n) => z.val) h)⟩
  colors := fun t => first_palette hn (TailPlus.Top.low t)
  extraMarked := fun _ => rfl
  ownerSafe := fun _ => by simp [depOwner]
  sendRecv := fun _ _ => by simp
  sendDonor := fun t r e => by
    have hc := congrArg (palette n hn) (core_tail _ _ _ r e.symm)
    rw [first_pal,first_palette] at hc
    have hv := congrArg Fin.val hc
    change 2*n=t.val at hv
    have ht := t.isLt
    unfold M at ht
    omega

def routes (hn : 0<n) : ∀ k : Bucket (M n), Route k (grp hn) tag
  | .inl i => ordRoute hn (.inl i)
  | .inr j => by
      by_cases e : j=last n
      · subst j; exact depRoute hn
      · have hj : j.val < M n-1 := by
          have ht := j.isLt
          have he : j.val≠2*n := fun u => e (Fin.ext u)
          unfold M at *
          omega
        exact ordRoute hn (.inr ⟨j.val,hj⟩)

theorem exceptional_top (n : ℕ) (hn : 0<n) :
    let m := 2*n+1
    let b := (m+2)*n+m+1
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  let m := M n
  let b := (m+2)*n+m+1
  change GridSpan 4 b (b+m+2) (expected 4 b (b+m+2))
  have hb : 4≤b := by dsimp [b,m,M];nlinarith
  have hc : m*(m+4)<2*b+m+4 := by dsimp [b,m,M];nlinarith
  rw [(long_rank_iff b m hb).mpr hc]
  have hs := slices hn (grp hn) tag (fun _ _ => rfl) (routes hn)
  have he : (M n+2)*n+2+(M n-1)=b := by dsimp [b,m,M];omega
  simpa only [Fintype.card_fin,he] using hs
#print axioms exceptional_top
end
end RectangularH3.OneSided.Many.TailActual.TopExceptional

namespace RectangularH3.OneSided.Many

/-- Every top residue, including the missing odd-width quotient. -/
theorem top_residue_complete (b m : ℕ) (hm : 2≤m)
    (hr : b%(m+2)=m+1) (hcrit : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  let n := b/(m+2)
  have hdiv := Nat.mod_add_div b (m+2)
  rw [hr] at hdiv
  have he : b=(m+2)*n+m+1 := by dsimp [n]; omega
  have hc : m*(m+4) < 2*((m+2)*n+m+1)+m+4 := by rw [←he]; exact hcrit
  rcases TailPlus.Top.top_room_or hc with h|h
  · exact TailPlus.Top.top_residue b m hm hr (Or.inr h) hcrit
  · have hn : 0<n := by omega
    rw [he,h]
    exact TailActual.TopExceptional.exceptional_top n hn

namespace Fifth

theorem fifth_gap_except_four_five (b : ℕ) (hb : 19≤b)
    (h4 : b%7≠4) (h5 : b%7≠5) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  by_cases h : b=20
  · subst b
    exact top_residue_complete 20 5 (by decide) (by decide) (by decide)
  · exact fifth_gap_except_four_five_twenty b hb h h4 h5

#print axioms top_residue_complete
#print axioms fifth_gap_except_four_five
end Fifth
end RectangularH3.OneSided.Many

namespace RectangularH3.OneSided.Many.Fifth

theorem small_6_14 {b : ℕ} (hs : Strict 4 b (b+7)) (hb : b≤14) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  have hl := hs.ordered₁
  have hu := hs.upper
  unfold Upper at hu
  have hc : b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Binary.all_grid_4_6 hs
  · exact Ternary.ternary_grid (by decide) Ternary.T4_7_14_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_8_15_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_9_16_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_10_17_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_11_18_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_12_19_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_13_20_verified
  · exact Ternary.ternary_grid (by decide) Ternary.T4_14_21_verified

#print axioms small_6_14
end RectangularH3.OneSided.Many.Fifth
