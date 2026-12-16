import PacketCanonical
import Mathlib.Data.Nat.ModEq

/-!
# Eight-word test for balanced cyclic packet counts

Mechanical counts are floor/ceiling increments. Consecutive two- and
three-term sums are floor/ceiling block increments as well. It is
enough to test at most eight three-bit words, ignoring words
incompatible with these exact constraints. This is a sufficient gate,
not a claim that every retained word occurs.
-/
namespace RectangularH3.Packet
open scoped BigOperators

def BalancedBlock (a r n v : ℕ) : Prop :=
  (n*r)/a ≤ v ∧ v ≤ (n*r)/a + if (n*r)%a=0 then 0 else 1

instance (a r n v : ℕ) : Decidable (BalancedBlock a r n v) := by
  unfold BalancedBlock
  infer_instance

theorem block_increment {a r i n : ℕ} (ha : 0<a) :
    BalancedBlock a r n (((i+n)*r)/a - (i*r)/a) := by
  unfold BalancedBlock
  rw [Nat.add_mul,Nat.add_div ha, Nat.add_assoc, Nat.add_sub_cancel_left]
  by_cases h : (n*r)%a=0
  · have hm := Nat.mod_lt (i*r) ha
    simp [h, show ¬a ≤ (i*r)%a by omega]
  · simp only [h,if_false]
    split <;> omega

theorem count_bit {a r i : ℕ} (ha : 0<a) :
    ∃ q : Bool, countAt a r i=r/a+(if q then 1 else 0) := by
  have h := block_increment (r:=r) (i:=i) (n:=1) ha
  unfold BalancedBlock at h
  simp only [Nat.one_mul] at h
  change r/a ≤ countAt a r i ∧ _ at h
  by_cases he : countAt a r i=r/a
  · exact ⟨false,by simpa using he⟩
  · refine ⟨true,?_⟩
    have hmax : countAt a r i ≤ r/a+1 := h.2.trans (Nat.add_le_add_left (by split <;> decide) _)
    have hmin := h.1
    change countAt a r i = r/a+1
    omega

theorem two_counts (a r i : ℕ) :
    countAt a r i+countAt a r (i+1) = ((i+2)*r)/a-(i*r)/a := by
  have hm : (i*r)/a ≤ ((i+1)*r)/a := Nat.div_le_div_right
    (Nat.mul_le_mul_right r (by omega))
  have hn : ((i+1)*r)/a ≤ ((i+2)*r)/a := Nat.div_le_div_right
    (Nat.mul_le_mul_right r (by omega))
  unfold countAt
  rw [show i+1+1=i+2 by omega]
  omega

theorem three_counts (a r i : ℕ) :
    countAt a r i+countAt a r (i+1)+countAt a r (i+2) =
      ((i+3)*r)/a-(i*r)/a := by
  rw [two_counts]
  have hm : (i*r)/a ≤ ((i+2)*r)/a := Nat.div_le_div_right
    (Nat.mul_le_mul_right r (by omega))
  have hn : ((i+2)*r)/a ≤ ((i+3)*r)/a := Nat.div_le_div_right
    (Nat.mul_le_mul_right r (by omega))
  unfold countAt
  rw [show i+2+1=i+3 by omega]
  omega

theorem count_period {a : ℕ} (ha : 0<a) (r i n : ℕ) :
    countAt a r (i+a*n)=countAt a r i := by
  unfold countAt
  rw [show (i+a*n+1)*r=(i+1)*r+a*(n*r) by ring,
    show (i+a*n)*r=i*r+a*(n*r) by ring]
  rw [Nat.add_mul_div_left _ _ ha,Nat.add_mul_div_left _ _ ha]
  omega

theorem count_mod {a : ℕ} (ha : 0<a) (r i : ℕ) :
    countAt a r (i%a)=countAt a r i := by
  have h := count_period ha r (i%a) (i/a)
  rw [Nat.add_comm (i%a),Nat.div_add_mod] at h
  exact h.symm

theorem rotate_val {a : ℕ} (ha : 1<a) (i : Fin a) :
    (finRotate a i).val=(i.val+1)%a := by
  let _ : NeZero a := i.neZero
  rw [finRotate_apply,Fin.val_add]
  simp [Nat.mod_eq_of_lt ha]

def EightWordGate (a b c : ℕ) : Prop :=
  let r := expected a b c
  let entry := fun bit : Bool => r/a + (if bit then 1 else 0)
  ∀ m p s : Bool,
    BalancedBlock a r 1 (entry m) → BalancedBlock a r 1 (entry p) →
    BalancedBlock a r 1 (entry s) →
    BalancedBlock a r 2 (entry m+entry p) → BalancedBlock a r 2 (entry p+entry s) →
    BalancedBlock a r 3 (entry m+entry p+entry s) →
    PrimaryCut b c r (entry s) (entry p) (entry m)

instance (a b c : ℕ) : Decidable (EightWordGate a b c) := by
  unfold EightWordGate
  infer_instance

theorem eight_word_canonical {a b c : ℕ} (ha : 1<a) (h : EightWordGate a b c) :
    CanonicalPrimary a b c := by
  let r := expected a b c
  intro i
  have ha' : 0<a := by omega
  have h₁ : countAt a r (finRotate a i).val = countAt a r (i.val+1) := by
    rw [rotate_val ha, count_mod ha']
  have h₂ : countAt a r (finRotate a (finRotate a i)).val = countAt a r (i.val+2) := by
    calc
      countAt a r (finRotate a (finRotate a i)).val = countAt a r ((finRotate a i).val+1) := by
        rw [rotate_val ha, count_mod ha']
      _ = countAt a r (i.val+2) := by
        rw [rotate_val ha, ← count_mod ha' r (((i.val+1)%a)+1), Nat.mod_add_mod, count_mod ha']
  change PrimaryCut b c r (countAt a r (finRotate a (finRotate a i)).val)
    (countAt a r (finRotate a i).val) (countAt a r i.val)
  rw [h₁,h₂]
  obtain ⟨m,hm⟩ := count_bit (r:=r) (i:=i.val) ha'
  obtain ⟨p,hp⟩ := count_bit (r:=r) (i:=i.val+1) ha'
  obtain ⟨s,hs⟩ := count_bit (r:=r) (i:=i.val+2) ha'
  have htest := h m p s
  dsimp only at htest
  rw [← hm,← hp,← hs] at htest
  apply htest
  · simpa only [countAt] using block_increment (r:=r) (i:=i.val) (n:=1) ha'
  · simpa only [countAt] using block_increment (r:=r) (i:=i.val+1) (n:=1) ha'
  · simpa only [countAt] using block_increment (r:=r) (i:=i.val+2) (n:=1) ha'
  · rw [two_counts]; exact block_increment ha'
  · rw [show i.val+2 = (i.val+1)+1 by omega,two_counts]; exact block_increment ha'
  · rw [three_counts]; exact block_increment ha'

theorem grid_of_eight_words {a b c : ℕ} (hs : Strict a b c) (h : EightWordGate a b c) :
    GridSpan a b c (expected a b c) :=
  canonical_gate hs (eight_word_canonical (by have := hs.first; omega) h)

#print axioms block_increment
#print axioms eight_word_canonical
#print axioms grid_of_eight_words

end RectangularH3.Packet
