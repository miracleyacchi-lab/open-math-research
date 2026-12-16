import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Rewrite
import Lean.Elab.Tactic.Unfold

/-! Exact integer token counts, translation of CENTERED (2).
This is intentionally pure Nat and precedes the actual slot-lift
theorem. No floating-point rank or genericity is used. -/
namespace RectangularH3.Centered

/-- The first n bits of a two-destination token mask. -/
def prefixSum (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => prefixSum u j + u j

/-- All core columns in CENTERED (2), ordinary rows omitted. -/
def row (d : Nat) (u : Nat → Nat) (j : Nat) : Nat :=
  prefixSum u (min j d) + (d-j)*u j

/-- At a tail, the same formula applies because q≤d. -/
theorem row_tail {d q j : Nat} (hq : q ≤ d) (hj : j < q) (u : Nat → Nat) :
    row d u j = prefixSum u j + (d-j)*u j := by
  unfold row
  rw [Nat.min_eq_left (by omega)]

theorem prefixSum_le (u : Nat → Nat) (h : ∀ j, u j ≤ 1) (j : Nat) :
    prefixSum u j ≤ j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [prefixSum]
    have := h j
    omega

theorem row_le (d : Nat) (u : Nat → Nat) (h : ∀ j, u j ≤ 1) (j : Nat) :
    row d u j ≤ d := by
  have p := prefixSum_le u h (min j d)
  have v := Nat.mul_le_mul_left (d-j) (h j)
  rw [Nat.mul_one] at v
  unfold row
  omega

/-- The packet has k core columns and q tail columns. -/
def own (d k : Nat) (core tail : Nat → Nat) (j : Nat) : Nat :=
  if j < k then row d core j else row d tail (j-k)

theorem own_le (d k : Nat) (core tail : Nat → Nat)
    (hc : ∀ j, core j ≤ 1) (ht : ∀ j, tail j ≤ 1) (j : Nat) :
    own d k core tail j ≤ d := by
  unfold own
  split
  · exact row_le d core hc _
  · exact row_le d tail ht _

/-- End loads in CENTERED: each reserved slot receives one ordinary
row, even when its selected derivative count is zero. -/
def primary (d z : Nat) : Nat := d+1-z
def secondary (z : Nat) : Nat := 1+z

theorem load {d z : Nat} (hz : z ≤ d) :
    0 < primary d z ∧ 0 < secondary z ∧
    primary d z + secondary z = d+2 := by
  unfold primary secondary
  omega

abbrev accumulate := prefixSum

/-- Summing may be done on the secondary counts. The actual row
contributions are transparent enough that no decision procedure is
used on an entire instantiated finite packet. -/
theorem total {d : Nat} (z : Nat → Nat) (hz : ∀ j, z j ≤ d) (n : Nat) :
    accumulate (primary d ∘ z) n + accumulate z n = n*(d+1) ∧
    accumulate (secondary ∘ z) n = n+accumulate z n := by
  induction n with
  | zero => exact ⟨(Nat.zero_mul (d+1)).symm,rfl⟩
  | succ n ih =>
    have h := hz n
    obtain ⟨ih₁, ih₂⟩ := ih
    have hp : primary d (z n) + z n = d + 1 :=
      Nat.sub_add_cancel (Nat.le_trans h (Nat.le_succ d))
    have hs : secondary (z n) = 1 + z n := rfl
    constructor
    · change (accumulate (primary d ∘ z) n + primary d (z n)) +
        (accumulate z n + z n) = (n+1)*(d+1)
      rw [Nat.succ_mul]
      have hstep :
          (accumulate (primary d ∘ z) n + primary d (z n)) +
              (accumulate z n + z n) =
            (accumulate (primary d ∘ z) n + accumulate z n) +
              (primary d (z n) + z n) := Nat.add_add_add_comm _ _ _ _
      rw [hstep,ih₁,hp]
    change accumulate (secondary ∘ z) n + secondary (z n) =
      (n+1) + (accumulate z n + z n)
    rw [ih₂,hs,Nat.add_add_add_comm]

/-- Exactly the derivative inequality (1), with ordinary rows excluded.
Incremented ordinary loads must not be counted again as derivatives. -/
theorem receiver {M d y prev X : Nat}
    (hy : y ≤ M*d) (hX : X+y ≤ M*d+prev) :
    X ≤ M*d-y+prev := by omega

#print axioms row_tail
#print axioms row_le
#print axioms own_le
#print axioms load
#print axioms total
#print axioms receiver
end RectangularH3.Centered
