import ThirdAllocationArithmeticBridgeNext
import ThirdCyclicShiftPlan102
import Mathlib.Tactic.SplitIfs
namespace RectangularH3.EarlyTransport46
abbrev BelowIx2159 (h : ℕ) := Fin (4*h+1)
def belowBit2159 (n : ℕ) : ℕ := if 0<n ∧ n%4=0 then 1 else 0
def belowPair2159 (h n : ℕ) : ℕ := belowBit2159 n + belowBit2159 (if n+1<4*h+1 then n+1 else 0)
def belowPrevPair2159 (h n : ℕ) : ℕ := belowBit2159 n + belowBit2159 (if n=0 then 4*h else n-1)
def belowPrimary2159 (h n : ℕ) : ℕ := if n=0 then 2 else if n=4*h then 3 else if n+3<4*h+1 then n+3 else n+3-(4*h+1)
def belowRho2159 (h : ℕ) (hh : 2≤h) : BelowIx2159 h ≃ BelowIx2159 h :=
  (thirdRotate102 (4*h+1)).trans (Equiv.swap ⟨2,by omega⟩ ⟨3,by omega⟩)

theorem below_pair_eq_one_2159 {h n : ℕ} (hn : n<4*h+1) :
    belowPair2159 h n=1 ↔ (0<n ∧ n%4=0) ∨ n%4=3 := by
  unfold belowPair2159
  split_ifs <;> simp only [belowBit2159] <;> split_ifs <;> omega

theorem below_pair_le_one_2159 {h n : ℕ} (_hn : n<4*h+1) : belowPair2159 h n≤1 := by
  unfold belowPair2159
  split_ifs <;> simp only [belowBit2159] <;> split_ifs <;> omega

theorem below_prev_pair_zero_2159 {h n : ℕ} (hh : 2≤h) (_hn : n<4*h+1) :
    belowPrevPair2159 h n=0 ↔ n=1 ∨ n%4=2 ∨ n%4=3 := by
  by_cases h0 : n=0
  · subst n
    simp [belowPrevPair2159,belowBit2159, show 0<4*h by omega]
  by_cases h1 : n=1
  · subst n
    simp [belowPrevPair2159,belowBit2159]
  have hp : 0<n-1 := by omega
  have hm : (n-1)%4=(n%4+3)%4 := by omega
  have hmod : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hmod with hmod|hmod|hmod|hmod <;>
    simp [belowPrevPair2159,belowBit2159,h0,h1,show 0<n by omega,hp,hm,hmod]

theorem below_primary_hit_2159 {h n : ℕ} (hh : 2≤h) (hn : n<4*h+1) :
    (belowPrevPair2159 h (belowPrimary2159 h n)=0 ∧ belowPrimary2159 h n≠2) ↔ belowPair2159 h n=1 := by
  rw [below_pair_eq_one_2159 hn, below_prev_pair_zero_2159 hh (by unfold belowPrimary2159; split_ifs <;> omega)]
  unfold belowPrimary2159
  split_ifs <;> omega

theorem below_primary_fin_val_2159 {h : ℕ} (hh : 2≤h) (i : BelowIx2159 h) :
    (belowRho2159 h hh i).val=belowPrimary2159 h i.val := by
  have hi := i.isLt
  have hr (j : BelowIx2159 h) : (finRotate (4*h+1) j).val=(j.val+1)%(4*h+1) := allocRotateValue_next (by omega) j
  have ht : (thirdRotate102 (4*h+1) i).val=(i.val+3)%(4*h+1) := by
    simp only [thirdRotate102,Equiv.trans_apply]
    rw [hr,hr,hr,Nat.mod_add_mod]
    change (((i.val+1)%(4*h+1))+2)%(4*h+1)=_
    rw [Nat.mod_add_mod]
  have ht' : (thirdRotate102 (4*h+1) i).val=
      if i.val+3<4*h+1 then i.val+3 else i.val+3-(4*h+1) := by
    rw [ht]
    split_ifs with hx
    · exact Nat.mod_eq_of_lt hx
    · rw [Nat.mod_eq_sub_mod (by omega : 4*h+1≤i.val+3)]
      exact Nat.mod_eq_of_lt (by omega)
  have h2 : thirdRotate102 (4*h+1) i = (⟨2,by omega⟩ : BelowIx2159 h) ↔ i.val=4*h := by
    constructor
    · intro e
      have hv := congrArg Fin.val e
      change (thirdRotate102 (4*h+1) i).val=2 at hv
      rw [ht'] at hv
      split_ifs at hv <;> omega
    · intro e
      apply Fin.ext
      change (thirdRotate102 (4*h+1) i).val=2
      rw [ht']
      split_ifs <;> omega
  have h3 : thirdRotate102 (4*h+1) i = (⟨3,by omega⟩ : BelowIx2159 h) ↔ i.val=0 := by
    constructor
    · intro e
      have hv := congrArg Fin.val e
      change (thirdRotate102 (4*h+1) i).val=3 at hv
      rw [ht'] at hv
      split_ifs at hv <;> omega
    · intro e
      apply Fin.ext
      change (thirdRotate102 (4*h+1) i).val=3
      rw [ht']
      split_ifs <;> omega
  unfold belowRho2159 belowPrimary2159
  simp only [Equiv.trans_apply,Equiv.swap_apply_def,h2,h3]
  by_cases hz : i.val=0
  · simp [hz,show h≠0 by omega]
  by_cases hf : i.val=4*h
  · simp [hf,show h≠0 by omega]
  simp only [hz,hf,ite_false]
  exact ht'

theorem below_next_val_2159 {h : ℕ} (hh : 2≤h) (i : BelowIx2159 h) :
    (finRotate (4*h+1) i).val = if i.val+1<4*h+1 then i.val+1 else 0 := by
  have hi := i.isLt
  rw [allocRotateValue_next (by omega : 3≤4*h+1)]
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [show i.val+1=4*h+1 by omega,Nat.mod_self]

theorem below_prev_val_2159 {h : ℕ} (hh : 2≤h) (g : BelowIx2159 h) :
    ((finRotate (4*h+1)).symm g).val = if g.val=0 then 4*h else g.val-1 := by
  let i := (finRotate (4*h+1)).symm g
  have hi := i.isLt
  have he : (finRotate (4*h+1) i).val=g.val := congrArg Fin.val (Equiv.apply_symm_apply _ _)
  rw [below_next_val_2159 hh] at he
  change i.val = _
  split_ifs at he with hh' <;> split_ifs <;> omega

theorem below_primary_legal_2159 {h : ℕ} (hh : 2≤h) (i : BelowIx2159 h) :
    i≠belowRho2159 h hh i ∧ finRotate (4*h+1) i≠belowRho2159 h hh i := by
  have hi := i.isLt
  constructor <;> intro e <;> have hv := congrArg Fin.val e
  · rw [below_primary_fin_val_2159 hh] at hv
    unfold belowPrimary2159 at hv
    split_ifs at hv <;> omega
  · rw [below_next_val_2159 hh,below_primary_fin_val_2159 hh] at hv
    unfold belowPrimary2159 at hv
    split_ifs at hv <;> omega
#print axioms below_primary_fin_val_2159
#print axioms below_primary_hit_2159
#print axioms below_primary_legal_2159
end RectangularH3.EarlyTransport46
