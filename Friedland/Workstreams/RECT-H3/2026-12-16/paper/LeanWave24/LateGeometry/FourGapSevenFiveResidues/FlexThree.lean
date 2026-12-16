import TailFlexGrid
import FlexReserve
import Mathlib.Tactic.Linarith

namespace RectangularH3.OneSided.Many.TailFlex.Three
open TailPlus (Tail Wide)
noncomputable section
set_option linter.unusedSectionVars false
variable {m n : ℕ} [NeZero m]

abbrev Q := Tail (Fin 1)

def grp : Wide m n (Fin 1) → Fin m := Sum.elim group (fun _ => 0)
def ord : Q → Bucket m := Sum.elim Sum.inl (fun _ => .inr 0)
def tag : Labels (Wide m n (Fin 1)) m → Bucket m :=
  Sum.elim (Sum.elim Prod.fst ord) (fun d => .inr ((Offset.prev m).symm d))

def cross : Q → Q := Sum.elim (fun _ => .inr 0) (fun _ => .inl 0)

theorem cross_ne (q : Q) : cross q ≠ q := by cases q <;> simp [cross]

def ordRoute (h : m≤2*n) (q : Q) :
    Route h (ord q) (grp (m:=m) (n:=n)) tag where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  donorSafe := fun _ => by simp
  send := ⟨fun _ => .inr (cross q),fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun _ e => cross_ne q (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp

def depRouteOver (h : m≤2*n) (j : Fin m) (p : Wide m n (Fin 1))
    (hp : grp p=Offset.prev m j)
    (hown : p≠.inl (Offset.reserve h j)) (hrec : ∀ i, p≠.inl (.inr j,i))
    (hdon : ∀ r, p≠.inl (donor h (.inr j) r)) :
    Route h (.inr j) (grp (m:=m) (n:=n)) tag where
  owner := .inl (Offset.reserve h j)
  extra := none
  extraKind := Or.inr rfl
  extraPair := by
    change Sum.inr ((Offset.prev m).symm (group (Offset.reserve h j)))=Sum.inr j
    rw [Offset.reserve_group,Equiv.symm_apply_apply]
  recvSafe := fun i e => Offset.reserve_no_recv h j i (Sum.inl.inj e.symm)
  donorSafe := fun r e => Offset.reserve_no_donor h j r (Sum.inl.inj e.symm)
  send := ⟨fun _ => p,fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => Offset.prev m j,fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => hp
  extraMarked := fun _ => by
    change Sum.inr ((Offset.prev m).symm ((Offset.prev m) j)) = Sum.inr j
    rw [Equiv.symm_apply_apply]
  ownerSafe := fun _ => hown
  sendRecv := fun _ => hrec
  sendDonor := fun _ => hdon

def depRoute (w : 2*m≤n) (h : m≤2*n) (j : Fin m) :
    Route h (.inr j) (grp (m:=m) (n:=n)) tag :=
  depRouteOver h j (.inl (fresh w (Offset.prev m j)))
    (fresh_group w _) (fun e => fresh_no_owner w h _ j (Sum.inl.inj e))
    (fun i e => fresh_no_recv w _ j i (Sum.inl.inj e))
    (fun r e => fresh_no_donor w h (.inr j) _ r (Sum.inl.inj e))

def route (w : 2*m≤n) (h : m≤2*n) :
    ∀ k : Bucket m, Route h k (grp (m:=m) (n:=n)) tag
  | .inl i => ordRoute h (.inl i)
  | .inr j => by
    by_cases e : j=0
    · subst j
      exact ordRoute h (.inr 0)
    · exact depRoute w h j

theorem third_residue_grid (w : 2*m≤n) :
    let b := (m+2)*n+3
    GridSpan 4 b (b+m+2) (2*b+m) := by
  have hm := NeZero.pos m
  have hs := slices (by omega : 0<n) (by omega : m≤2*n) grp tag
    (fun _ => rfl) (fun _ _ => rfl) (route w (by omega))
  simpa only [Fintype.card_fin,Nat.add_assoc,Nat.reduceAdd] using hs

theorem third_residue (b m : ℕ) (hm : 0<m)
    (hr : b%(m+2)=3) (hw : 2*m≤b/(m+2)) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have he := Nat.mod_add_div b (m+2)
  rw [hr] at he
  have hb : b=(m+2)*(b/(m+2))+3 := by omega
  have hpos : 0<b/(m+2) := by omega
  have hb' : 4≤b := by rw [hb]; nlinarith
  have hbudget := Nat.mul_le_mul_left (m+2) hw
  have hcrit : m*(m+4)<2*b+m+4 := by rw [hb]; nlinarith
  rw [(long_rank_iff b m hb').mpr hcrit,hb]
  exact third_residue_grid hw

#print axioms third_residue_grid
#print axioms third_residue
end
end RectangularH3.OneSided.Many.TailFlex.Three
