import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic

/-! NEAR12 §1 and SPLIT_LADDER §1, zero-tail packets:
the chosen derivative at evaluation v is indexed by a distinct other
core point j, and its token has the index min(v,j). -/
namespace RectangularH3.SmallWide.Near131

def chooses (d v j : ℕ) : Prop :=
  j ≠ v ∧ (j < d ∨ j = d ∧ v < d)

/-- All genuine incidences of one token: its own evaluation at v=i,
or an incoming occurrence j=i at another evaluation. -/
theorem chooses_token_iff {d k i v j : ℕ} (hid : i < d)
    (hv : v < k) :
    chooses d v j ∧ min v j = i ↔
      (v = i ∧ j ∈ Finset.Icc (i+1) d) ∨
      (j = i ∧ v ∈ Finset.Ico (i+1) k) := by
  simp only [chooses,Finset.mem_Icc,Finset.mem_Ico]
  rcases le_total v j with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

def tokenWeight (d k i : ℕ) : ℕ :=
  (Finset.Icc (i+1) d).card + (Finset.Ico (i+1) k).card

theorem tokenWeight_eq {d k i : ℕ} (hi : i < d) (hk : d < k) :
    tokenWeight d k i = d+k-1-2*i := by
  rw [tokenWeight,Nat.card_Icc,Nat.card_Ico]
  omega

theorem tokenWeight_large_bound {d k i : ℕ} (hi : i < d)
    (hk : d+1 ≤ k) (hk' : k ≤ 2*d+1) :
    0 < tokenWeight d k i ∧ tokenWeight d k i ≤ 3*d := by
  rw [tokenWeight_eq hi (by omega)]
  omega

/-- The two distinguished genuine packets supply exactly one token of
each weight in [2,2*d+1], separated by parity. -/
def initialWeight (d : ℕ) : Bool × Fin d → ℕ :=
  fun (odd,i) => tokenWeight d (if odd then d+2 else d+1) i.val

@[simp] theorem initialWeight_even (d : ℕ) (i : Fin d) :
    initialWeight d (false,i) = 2*(d-i.val) := by
  change tokenWeight d (d+1) i.val = _
  rw [tokenWeight_eq i.isLt (by omega : d < d+1)]
  have hi := i.isLt
  omega

@[simp] theorem initialWeight_odd (d : ℕ) (i : Fin d) :
    initialWeight d (true,i) = 2*(d-i.val)+1 := by
  change tokenWeight d (d+2) i.val = _
  rw [tokenWeight_eq i.isLt (by omega : d < d+2)]
  have hi := i.isLt
  omega

theorem initialWeight_injective (d : ℕ) : Function.Injective (initialWeight d) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ hj
  have hi := i.isLt
  have hlt := j.isLt
  cases p <;> cases q <;>
    simp only [initialWeight_even,initialWeight_odd] at hj
  · have hij : i = j := Fin.ext (by omega)
    rw [hij]
  · exfalso; omega
  · exfalso; omega
  · have hij : i = j := Fin.ext (by omega)
    rw [hij]

theorem initialWeight_range {d : ℕ} (x : ℕ) :
    x ∈ Finset.Icc 2 (2*d+1) ↔ ∃ i : Bool × Fin d, initialWeight d i = x := by
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨hlo,hhi⟩
    have hn : x / 2 ≤ d := by omega
    have hpos : 0 < x / 2 := by omega
    let i : Fin d := ⟨d-x/2,by omega⟩
    have hm := Nat.mod_lt x (by decide : 0 < 2)
    have hx := Nat.mod_add_div x 2
    by_cases h : x % 2 = 0
    · refine ⟨(false,i),?_⟩
      rw [initialWeight_even]
      dsimp only [i]
      omega
    · refine ⟨(true,i),?_⟩
      rw [initialWeight_odd]
      dsimp only [i]
      omega
  · rintro ⟨⟨p,i⟩,rfl⟩
    have hi := i.isLt
    cases p <;>
      simp only [initialWeight_even,initialWeight_odd] <;> omega

#print axioms chooses_token_iff
#print axioms tokenWeight_eq
#print axioms initialWeight_injective
#print axioms initialWeight_range
end RectangularH3.SmallWide.Near131
