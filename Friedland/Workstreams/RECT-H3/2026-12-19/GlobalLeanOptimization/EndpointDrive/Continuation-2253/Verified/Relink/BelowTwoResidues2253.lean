import BelowQResidues2159
import ThirdCyclicShiftPlan102
import Mathlib.Tactic.SplitIfs
namespace RectangularH3.EarlyTransport46
abbrev BelowTwoIx2253 (h : ℕ) := Fin (4*h+2)
def belowTwoPair2253 (h n : ℕ) : ℕ := belowBit2159 n + belowBit2159 (if n+1<4*h+2 then n+1 else 0)
def belowTwoPrevPair2253 (h n : ℕ) : ℕ := belowBit2159 n + belowBit2159 (if n=0 then 4*h+1 else n-1)
def belowTwoPrimary2253 (h n : ℕ) : ℕ := if n+3<4*h+2 then n+3 else n+3-(4*h+2)
def belowTwoRho2253 (h : ℕ) (_hh : 2≤h) : BelowTwoIx2253 h ≃ BelowTwoIx2253 h := thirdRotate102 (4*h+2)

theorem below_two_pair_eq_one2253 {h n : ℕ} (hn : n<4*h+2) :
    belowTwoPair2253 h n=1 ↔ (0<n ∧ n%4=0) ∨ n%4=3 := by
  unfold belowTwoPair2253
  split_ifs <;> simp only [belowBit2159] <;> split_ifs <;> omega

theorem below_two_pair_le_one2253 {h n : ℕ} (_hn : n<4*h+2) : belowTwoPair2253 h n≤1 := by
  unfold belowTwoPair2253
  split_ifs <;> simp only [belowBit2159] <;> split_ifs <;> omega

theorem below_two_prev_pair_zero2253 {h n : ℕ} (hh : 2≤h) (_hn : n<4*h+2) :
    belowTwoPrevPair2253 h n=0 ↔ n=0 ∨ n=1 ∨ n%4=2 ∨ n%4=3 := by
  by_cases h0 : n=0
  · subst n
    simp [belowTwoPrevPair2253,belowBit2159, show 0<4*h+1 by omega, show (4*h+1)%4=1 by omega]
  by_cases h1 : n=1
  · subst n
    simp [belowTwoPrevPair2253,belowBit2159]
  have hp : 0<n-1 := by omega
  have hm : (n-1)%4=(n%4+3)%4 := by omega
  have hmod : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hmod with hmod|hmod|hmod|hmod <;>
    simp [belowTwoPrevPair2253,belowBit2159,h0,h1,show 0<n by omega,hp,hm,hmod]

theorem below_two_primary_hit2253 {h n : ℕ} (hh : 2≤h) (hn : n<4*h+2) :
    (belowTwoPrevPair2253 h (belowTwoPrimary2253 h n)=0 ∧ belowTwoPrimary2253 h n≠2 ∧ belowTwoPrimary2253 h n≠3) ↔ belowTwoPair2253 h n=1 := by
  rw [below_two_pair_eq_one2253 hn, below_two_prev_pair_zero2253 hh (by unfold belowTwoPrimary2253; split_ifs <;> omega)]
  unfold belowTwoPrimary2253
  split_ifs with hno
  · have hm : (n+3)%4=(n%4+3)%4 := by omega
    rw [hm]
    have hc : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases hc with hc|hc|hc|hc <;> simp [hc]
    all_goals omega
  · have hn' : n=4*h-1 ∨ n=4*h ∨ n=4*h+1 := by omega
    rcases hn' with hn'|hn'|hn' <;> subst n <;> omega

theorem below_two_primary_fin_val2253 {h : ℕ} (hh : 2≤h) (i : BelowTwoIx2253 h) :
    (belowTwoRho2253 h hh i).val=belowTwoPrimary2253 h i.val := by
  have hi := i.isLt
  have hr (j : BelowTwoIx2253 h) : (finRotate (4*h+2) j).val=(j.val+1)%(4*h+2) := allocRotateValue_next (by omega) j
  have ht : (thirdRotate102 (4*h+2) i).val=(i.val+3)%(4*h+2) := by
    simp only [thirdRotate102,Equiv.trans_apply]
    rw [hr,hr,hr,Nat.mod_add_mod]
    change (((i.val+1)%(4*h+2))+2)%(4*h+2)=_
    rw [Nat.mod_add_mod]
  have ht' : (thirdRotate102 (4*h+2) i).val=
      if i.val+3<4*h+2 then i.val+3 else i.val+3-(4*h+2) := by
    rw [ht]
    split_ifs with hx
    · exact Nat.mod_eq_of_lt hx
    · rw [Nat.mod_eq_sub_mod (by omega : 4*h+2≤i.val+3)]
      exact Nat.mod_eq_of_lt (by omega)
  exact ht'

theorem below_two_next_val2253 {h : ℕ} (hh : 2≤h) (i : BelowTwoIx2253 h) :
    (finRotate (4*h+2) i).val = if i.val+1<4*h+2 then i.val+1 else 0 := by
  have hi := i.isLt
  rw [allocRotateValue_next (by omega : 3≤4*h+2)]
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [show i.val+1=4*h+2 by omega,Nat.mod_self]

theorem below_two_prev_val2253 {h : ℕ} (hh : 2≤h) (g : BelowTwoIx2253 h) :
    ((finRotate (4*h+2)).symm g).val = if g.val=0 then 4*h+1 else g.val-1 := by
  let i := (finRotate (4*h+2)).symm g
  have hi := i.isLt
  have he : (finRotate (4*h+2) i).val=g.val := congrArg Fin.val (Equiv.apply_symm_apply _ _)
  rw [below_two_next_val2253 hh] at he
  change i.val = _
  split_ifs at he with hh' <;> split_ifs <;> omega

theorem below_two_primary_legal2253 {h : ℕ} (hh : 2≤h) (i : BelowTwoIx2253 h) :
    i≠belowTwoRho2253 h hh i ∧ finRotate (4*h+2) i≠belowTwoRho2253 h hh i := by
  have hi := i.isLt
  constructor <;> intro e <;> have hv := congrArg Fin.val e
  · rw [below_two_primary_fin_val2253 hh] at hv
    unfold belowTwoPrimary2253 at hv
    split_ifs at hv <;> omega
  · rw [below_two_next_val2253 hh,below_two_primary_fin_val2253 hh] at hv
    unfold belowTwoPrimary2253 at hv
    split_ifs at hv <;> omega
#print axioms below_two_primary_fin_val2253
#print axioms below_two_primary_hit2253
#print axioms below_two_primary_legal2253
end RectangularH3.EarlyTransport46
