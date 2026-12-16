import FifthThreeLayout
import TailFlexGrid
import Mathlib.Data.Fin.SuccPred

namespace RectangularH3.OneSided.Many.TailFlex.FifthThree
open TailPlus (Tail Wide)
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

abbrev Q := Tail (Fin 1)
abbrev P (n : ℕ) := Wide 5 n (Fin 1)

def qidx : Q ≃ Fin 3 := Fintype.equivFinOfCardEq (by simp [Q,Tail])
def special (n : ℕ) : Fin 5 := (Offset.prev 5).symm (extraColour n).castSucc

theorem prevZero : Offset.prev 5 (0 : Fin 5) = 4 := by decide +kernel

theorem special_ne_zero (n : ℕ) : special n ≠ 0 := by
  intro e
  have he := congrArg (Offset.prev 5) e
  rw [special,Equiv.apply_symm_apply,prevZero] at he
  have hv := congrArg Fin.val he
  have hd := (extraColour n).isLt
  change (extraColour n).val=4 at hv
  omega

def palette (n : ℕ) (q : Q) : Fin 5 :=
  ((extraColour n).succAbove (qidx q)).castSucc

def grp (n : ℕ) : P n → Fin 5 := Sum.elim group (palette n)
def ord (n : ℕ) : Q → Bucket 5 := Sum.elim Sum.inl (fun _ => .inr (special n))

def dep (n : ℕ) (d : Fin 5) : Bucket 5 :=
  if d=(extraColour n).castSucc then .inr 0 else .inr ((Offset.prev 5).symm d)

def tag (n : ℕ) : Labels (P n) 5 → Bucket 5 :=
  Sum.elim (Sum.elim Prod.fst (ord n)) (dep n)

def cross : Q → Q := Sum.elim (fun _ => .inr 0) (fun _ => .inl 0)

theorem cross_ne (q : Q) : cross q ≠ q := by cases q <;> simp [cross]

def ordRoute (h : 5≤2*n) (q : Q) :
    Route h (ord n q) (grp n) (tag n) where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  donorSafe := fun _ => by simp
  send := ⟨fun _ => .inr (cross q),fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => palette n (cross q),fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun _ e => cross_ne q (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp

def depRoute (h : 5≤2*n) (j : Fin 5) (p : P n) (d : Fin 5)
    (hp : grp n p=d) (hmark : dep n d=.inr j) (hpair : dep n (Offset.prev 5 j)=.inr j)
    (hown : p≠.inl (Offset.reserve h j)) (hrec : ∀ i, p≠.inl (.inr j,i))
    (hdon : ∀ r, p≠.inl (donor h (.inr j) r)) :
    Route h (.inr j) (grp n) (tag n) where
  owner := .inl (Offset.reserve h j)
  extra := none
  extraKind := Or.inr rfl
  extraPair := by
    change dep n (group (Offset.reserve h j))=.inr j
    rw [Offset.reserve_group,hpair]
  recvSafe := fun i e => Offset.reserve_no_recv h j i (Sum.inl.inj e.symm)
  donorSafe := fun r e => Offset.reserve_no_donor h j r (Sum.inl.inj e.symm)
  send := ⟨fun _ => p,fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => d,fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => hp
  extraMarked := fun _ => hmark
  ownerSafe := fun _ => hown
  sendRecv := fun _ => hrec
  sendDonor := fun _ => hdon

theorem dep_prev (j : Fin 5) (hj : j≠special n) : dep n (Offset.prev 5 j)=.inr j := by
  unfold dep
  have he : Offset.prev 5 j ≠ (extraColour n).castSucc := by
    intro e
    exact hj ((Offset.prev 5).injective (e.trans ((Offset.prev 5).apply_symm_apply _).symm))
  rw [if_neg he,Equiv.symm_apply_apply]

def zeroRoute (hn : 2≤n) (h : 5≤2*n) : Route h (.inr 0) (grp n) (tag n) :=
  depRoute h 0 (.inl (reserve3 hn)) (extraColour n).castSucc
    (reserve3_colour hn) (if_pos rfl) (dep_prev 0 (special_ne_zero n).symm)
    (fun e => reserve3_no_owner hn h (Sum.inl.inj e))
    (fun i e => by have z := Sum.inl.inj e; simp [reserve3] at z)
    (fun r e => reserve3_no_donor hn h r (Sum.inl.inj e))

theorem find_tint (j : Fin 5) (hj : j≠special n) (hz : j≠0) :
    ∃ q : Q, palette n q=Offset.prev 5 j := by
  let d := Offset.prev 5 j
  have h4 : d.val<4 := by
    have hh : d≠4 := fun he => hz ((Offset.prev 5).injective (he.trans prevZero.symm))
    have hd := d.isLt
    by_contra! h
    exact hh (Fin.ext (by change d.val=4;omega))
  let dm : Fin 4 := ⟨d.val,h4⟩
  have hh : dm≠extraColour n := by
    intro e
    have he := congrArg Fin.castSucc e
    change d=(extraColour n).castSucc at he
    exact hj ((Offset.prev 5).injective (he.trans ((Offset.prev 5).apply_symm_apply _).symm))
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hh
  refine ⟨qidx.symm i,?_⟩
  unfold palette
  rw [Equiv.apply_symm_apply,hi]
  rfl

def otherRoute (h : 5≤2*n) (j : Fin 5) (hj : j≠special n) (hz : j≠0) :
    Route h (.inr j) (grp n) (tag n) := by
  let q := Classical.choose (find_tint (n:=n) j hj hz)
  have he : palette n q=Offset.prev 5 j := Classical.choose_spec (find_tint j hj hz)
  exact depRoute h j (.inr q) (Offset.prev 5 j) he (dep_prev j hj) (dep_prev j hj)
    (by simp) (fun _ => by simp) (fun _ => by simp)

def routes (hn : 3≤n) : ∀ k : Bucket 5, Route (by omega : 5≤2*n) k (grp n) (tag n)
  | .inl i => ordRoute (by omega) (.inl i)
  | .inr j => by
    by_cases e : j=0
    · subst j; exact zeroRoute (by omega) (by omega)
    by_cases h : j=special n
    · subst j; exact ordRoute (by omega) (.inr 0)
    · exact otherRoute (by omega) j h e

theorem fifth_three_exact (b : ℕ) (hb : 19≤b) (hr : b%7=3) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  have h : 3≤b/7 := by omega
  have he : b=(5+2)*(b/7)+2+1 := by omega
  change GridSpan 4 b (b+5+2) (expected 4 b (b+5+2))
  rw [(long_rank_iff b 5 (by omega)).mpr (by omega),he]
  simpa only [Fintype.card_fin] using slices (by omega : 0<b/7)
    (by omega : 5≤2*(b/7)) (grp (b/7)) (tag (b/7))
    (fun _ => rfl) (fun _ _ => rfl) (routes h)

#print axioms fifth_three_exact
end
end RectangularH3.OneSided.Many.TailFlex.FifthThree
