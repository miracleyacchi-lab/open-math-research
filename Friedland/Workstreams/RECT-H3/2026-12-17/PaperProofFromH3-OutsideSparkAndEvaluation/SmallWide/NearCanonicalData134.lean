import NearPairedGrid134
import EarlyThirdBudgetIdentity100
import EarlyThirdBalancedPointwise100

/-! Canonical NEAR12 data, with no caller-supplied aggregate balance.
The signed arithmetic uses the paper's single global ceiling surplus. -/
namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near133 RectangularH3.EarlyTransport46
open scoped BigOperators Nat
noncomputable section

variable {a b c : ℕ}

abbrev rank (a b c : ℕ) := expected a b c
abbrev owners (a b c : ℕ) := balancedOwner100 a (rank a b c)
abbrev degree (a b c : ℕ) := thirdDegree100 a b (rank a b c)

def surplus (a b c : ℕ) : ℕ := rank a b c*(a+b+c-2)-a*b*c
abbrev slacks (a b c : ℕ) := balancedOwner100 a (surplus a b c)

abbrev slots (a b c : ℕ) := e (c:=c) (M:=owners a b c) (finRotate a)

abbrev demand (a b c : ℕ) (g : Fin a) : ℤ :=
  ((slots a b c g * (b-owners a b c g) : ℕ):ℤ) -
    N (r:=rank a b c) (M:=owners a b c) (finRotate a) g

def delta (a b c : ℕ) (off : Fin a) (i : Fin a) : ℤ :=
  ((owners a b c i * degree a b c i : ℕ):ℤ) -
    demand a b c (finCycle off i) - slacks a b c (finCycle off i)

abbrev roomMin (a b c : ℕ) (off : Fin a) (i : Fin a) : ℕ :=
  min (slots a b c (finCycle off i)) (slots a b c (finCycle off (finRotate a i)))

theorem surplus_cast (ha : 2≤a) :
    (surplus a b c : ℤ) = (rank a b c : ℤ)*((a:ℤ)+b+c-2)-(a:ℤ)*b*c := by
  have hd : 0 < a+b+c-2 ∨ a+b+c = 2 := by omega
  have hpos : a*b*c ≤ rank a b c*(a+b+c-2) := by
    rcases hd with hd|hd
    · rw [mul_comm (rank a b c)]
      exact (ceilDiv_le_iff_le_mul hd).mp (le_rfl (a:=rank a b c))
    · have hb : b=0 := by omega
      simp [hb]
  unfold surplus
  rw [Nat.cast_sub hpos]
  push_cast [Nat.cast_sub (show 2≤a+b+c by omega)]
  rfl

theorem shift_commute {n : ℕ} (off i : Fin (n+1)) :
    finCycle off (finRotate (n+1) i) = finRotate (n+1) (finCycle off i) := by
  simp [add_right_comm]

/-- The offset condition in NEAR12 §1 makes both donors exterior at
each of their two receivers, including wraparound. -/
theorem shift_outside {n : ℕ} (off : Fin (n+1)) (hlo : 2≤off.val) (hhi : off.val+2≤n+1) :
    ∀ i, i ≠ finCycle off i ∧ finRotate (n+1) i ≠ finCycle off i ∧
      i ≠ finCycle off (finRotate (n+1) i) ∧
      finRotate (n+1) i ≠ finCycle off (finRotate (n+1) i) := by
  have hone : (1 : Fin (n+1)).val = 1 := by
    change 1 % (n+1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hz : (0 : Fin (n+1)) ≠ off := fun h => by
    have he := congrArg Fin.val h
    rw [Fin.val_zero] at he
    omega
  have ho : (1 : Fin (n+1)) ≠ off := fun h => by
    have he := congrArg Fin.val h
    rw [hone] at he
    omega
  have hzo : (0 : Fin (n+1)) ≠ 1+off := fun h => by
    have he := congrArg Fin.val h
    rw [Fin.val_zero,Fin.val_add,hone,Nat.mod_eq_of_lt (by omega)] at he
    omega
  intro i
  simp only [finRotate_apply,finCycle_apply]
  exact ⟨fun h => hz (add_left_cancel (by rw [add_zero]; exact h : i+0=i+off)),
    fun h => ho (add_left_cancel h),
    fun h => hzo (add_left_cancel (by simpa only [add_zero,add_assoc] using h)),
    fun h => hz (add_left_cancel (by simpa using h : (i+1)+0=(i+1)+off))⟩

theorem canonical_delta_zero {n : ℕ} (ha : 2≤n+1) (off : Fin (n+1))
    (bm : ∀ g, owners (n+1) b c g ≤ b)
    (ct : ∀ g, owners (n+1) b c g + owners (n+1) b c ((finRotate (n+1)).symm g) ≤ c)
    (full : ∀ g, b ≤ owners (n+1) b c g + owners (n+1) b c ((finRotate (n+1)).symm g)) :
    ∑ i, delta (n+1) b c off i = 0 := by
  let A := n+1
  let M := owners A b c
  let R := rank A b c
  let d := degree A b c
  let rot := finRotate A
  let X := demand A b c
  let s := slacks A b c
  have ha0 : 0<A := by dsimp [A]; omega
  have hR : ∑ g, (M g:ℤ) = (R:ℤ) := by exact_mod_cast balanced_owner_total100 ha0 (R:=R)
  have hS : ∑ g, (s g:ℤ) = (surplus A b c : ℤ) := by
    exact_mod_cast balanced_owner_total100 ha0 (R:=surplus A b c)
  have hx (g : Fin A) :
      X g = ((b:ℤ)-M g)*((c:ℤ)-(M g+M (rot.symm g))) -
        ((R:ℤ)-M g-M (rot.symm g)) := by
    have hr := third_balanced_head_le_rank100 ha (R:=R) g
    change (((c-(M g + M (rot.symm g))) * (b-M g) : ℕ):ℤ) -
      ((R-(M g+M (rot.symm g)) : ℕ):ℤ) = _
    rw [Nat.cast_mul,Nat.cast_sub (show M g + M (rot.symm g) ≤ c from ct g),
      Nat.cast_sub (show M g ≤ b from bm g),
      Nat.cast_sub (show M g+M (rot.symm g) ≤ R from hr),Nat.cast_add]
    ring
  have hdegree (i : Fin A) : (d i:ℤ) = (M i:ℤ) + M (rot i) - b := by
    have hi := full (rot i)
    change b≤M (rot i)+M (rot.symm (rot i)) at hi
    rw [rot.symm_apply_apply,add_comm] at hi
    change (((M i+M (rot i)-b : ℕ):ℤ)) = _
    rw [Nat.cast_sub hi,Nat.cast_add]
  have ht := third_signed_budget_identity100 b c R (fun g => (M g:ℤ)) rot hR
  have hb : (∑ g, X g)+(surplus A b c:ℤ) = ∑ g, ((M g*d g : ℕ):ℤ) := by
    rw [surplus_cast ha]
    simp only [hx,Nat.cast_mul,hdegree]
    simpa only [mul_comm] using ht
  change (∑ i : Fin A, (((M i*d i : ℕ):ℤ)-X (finCycle off i)-(s (finCycle off i):ℤ))) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,Equiv.sum_comp (finCycle off) X,
    Equiv.sum_comp (finCycle off) (fun g => (s g:ℤ)), hS,← hb]
  ring

#print axioms surplus_cast
#print axioms shift_outside
#print axioms canonical_delta_zero
end
end RectangularH3.SmallWide.Near134
