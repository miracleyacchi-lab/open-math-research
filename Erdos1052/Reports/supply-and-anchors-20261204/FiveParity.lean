import Std

/-! Final dyadic obstruction for the five-anchor geometries whose largest
prime base exceeds 20000. Python and the accompanying paper recover the
geometries from the binary source. The kernel checks these extracted rows. -/
namespace Erdos1052.FiveParity

structure Row where
  a : Nat
  extensions : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  oddAllowedMask : Nat
  multiplicity : Nat
  deriving DecidableEq

/-- Each root of odd exponent costs h units; an even exponent costs one.
The maximum also works for an abstract row whose h might be zero. -/
def cap (r : Row) : Nat :=
  6 + r.extensions + max 1 r.h1 + max 1 r.h2 + max 1 r.h3

def cost (r : Row) (o1 o2 o3 : Bool) : Nat :=
  6 + r.extensions + (if o1 then r.h1 else 1) +
    (if o2 then r.h2 else 1) + (if o3 then r.h3 else 1)

private theorem charge_le (h : Nat) (o : Bool) :
    (if o then h else 1) ≤ max 1 h := by
  cases o
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

theorem cost_le_cap (r : Row) (o1 o2 o3 : Bool) :
    cost r o1 o2 o3 ≤ cap r := by
  unfold cost cap
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (charge_le r.h1 o1) _) (charge_le r.h2 o2)) (charge_le r.h3 o3)

/-- Three units below the target is the sharp uniform gap in this data. -/
def enoughGap (r : Row) : Bool := decide (cap r + 3 ≤ r.a + 1)

-- BEGIN EXTRACTED SIGNATURES
def rows18 : List Row := [
  ⟨18, 6, 1, 1, 2, 7, 1⟩]

def rows20 : List Row := [
  ⟨20, 0, 1, 1, 1, 4, 3⟩,
  ⟨20, 0, 1, 1, 1, 6, 3⟩,
  ⟨20, 0, 1, 1, 2, 2, 2⟩,
  ⟨20, 0, 1, 1, 2, 6, 2⟩,
  ⟨20, 0, 1, 1, 3, 2, 1⟩,
  ⟨20, 0, 1, 1, 4, 2, 1⟩,
  ⟨20, 0, 1, 1, 5, 6, 1⟩,
  ⟨20, 1, 1, 1, 1, 4, 11⟩,
  ⟨20, 1, 1, 1, 1, 6, 10⟩,
  ⟨20, 1, 1, 1, 2, 2, 7⟩,
  ⟨20, 1, 1, 1, 2, 6, 8⟩,
  ⟨20, 1, 1, 1, 3, 2, 3⟩,
  ⟨20, 1, 1, 1, 3, 6, 2⟩,
  ⟨20, 1, 1, 1, 4, 2, 2⟩,
  ⟨20, 1, 1, 1, 4, 6, 1⟩,
  ⟨20, 1, 1, 1, 5, 6, 3⟩,
  ⟨20, 1, 1, 1, 7, 6, 1⟩,
  ⟨20, 2, 1, 1, 1, 4, 8⟩,
  ⟨20, 2, 1, 1, 1, 6, 10⟩,
  ⟨20, 2, 1, 1, 2, 2, 5⟩,
  ⟨20, 2, 1, 1, 2, 6, 9⟩,
  ⟨20, 2, 1, 1, 3, 2, 2⟩,
  ⟨20, 2, 1, 1, 3, 6, 2⟩,
  ⟨20, 2, 1, 1, 4, 2, 1⟩,
  ⟨20, 2, 1, 1, 4, 6, 2⟩,
  ⟨20, 2, 1, 1, 5, 6, 3⟩,
  ⟨20, 2, 1, 1, 7, 6, 1⟩,
  ⟨20, 3, 1, 1, 1, 6, 3⟩,
  ⟨20, 3, 1, 1, 2, 6, 4⟩,
  ⟨20, 3, 1, 1, 4, 6, 2⟩,
  ⟨20, 3, 1, 1, 5, 6, 1⟩,
  ⟨20, 4, 1, 1, 2, 6, 1⟩,
  ⟨20, 4, 1, 1, 4, 6, 1⟩]

def rows28 : List Row := [
  ⟨28, 0, 1, 1, 1, 4, 3⟩,
  ⟨28, 0, 1, 1, 1, 6, 3⟩,
  ⟨28, 0, 1, 1, 2, 2, 2⟩,
  ⟨28, 0, 1, 1, 2, 6, 2⟩,
  ⟨28, 0, 1, 1, 3, 2, 1⟩,
  ⟨28, 0, 1, 1, 4, 2, 1⟩,
  ⟨28, 0, 1, 1, 5, 6, 1⟩,
  ⟨28, 1, 1, 1, 1, 4, 8⟩,
  ⟨28, 1, 1, 1, 1, 6, 7⟩,
  ⟨28, 1, 1, 1, 2, 2, 5⟩,
  ⟨28, 1, 1, 1, 2, 6, 6⟩,
  ⟨28, 1, 1, 1, 3, 2, 2⟩,
  ⟨28, 1, 1, 1, 3, 6, 2⟩,
  ⟨28, 1, 1, 1, 4, 2, 1⟩,
  ⟨28, 1, 1, 1, 4, 6, 1⟩,
  ⟨28, 1, 1, 1, 5, 6, 2⟩,
  ⟨28, 1, 1, 1, 7, 6, 1⟩,
  ⟨28, 2, 1, 1, 1, 6, 3⟩,
  ⟨28, 2, 1, 1, 2, 6, 3⟩,
  ⟨28, 2, 1, 1, 4, 6, 1⟩,
  ⟨28, 2, 1, 1, 5, 6, 1⟩,
  ⟨28, 3, 1, 1, 2, 6, 1⟩,
  ⟨28, 3, 1, 1, 4, 6, 1⟩]

def rows32 : List Row := [
  ⟨32, 0, 1, 1, 1, 4, 1⟩,
  ⟨32, 0, 1, 1, 1, 6, 1⟩,
  ⟨32, 0, 1, 1, 2, 2, 1⟩,
  ⟨32, 0, 1, 1, 2, 6, 1⟩,
  ⟨32, 1, 1, 1, 1, 4, 9⟩,
  ⟨32, 1, 1, 1, 1, 6, 6⟩,
  ⟨32, 1, 1, 1, 2, 2, 6⟩,
  ⟨32, 1, 1, 1, 2, 6, 6⟩,
  ⟨32, 1, 1, 1, 3, 2, 2⟩,
  ⟨32, 1, 1, 1, 3, 6, 1⟩,
  ⟨32, 1, 1, 1, 4, 2, 1⟩,
  ⟨32, 1, 1, 1, 4, 6, 1⟩,
  ⟨32, 1, 1, 1, 5, 6, 1⟩,
  ⟨32, 1, 1, 1, 7, 6, 1⟩,
  ⟨32, 2, 1, 1, 1, 4, 8⟩,
  ⟨32, 2, 1, 1, 1, 6, 7⟩,
  ⟨32, 2, 1, 1, 2, 2, 5⟩,
  ⟨32, 2, 1, 1, 2, 6, 8⟩,
  ⟨32, 2, 1, 1, 3, 2, 2⟩,
  ⟨32, 2, 1, 1, 3, 6, 1⟩,
  ⟨32, 2, 1, 1, 4, 2, 1⟩,
  ⟨32, 2, 1, 1, 4, 6, 2⟩,
  ⟨32, 2, 1, 1, 5, 6, 2⟩,
  ⟨32, 2, 1, 1, 7, 6, 1⟩,
  ⟨32, 3, 1, 1, 1, 6, 2⟩,
  ⟨32, 3, 1, 1, 2, 6, 4⟩,
  ⟨32, 3, 1, 1, 4, 6, 2⟩,
  ⟨32, 3, 1, 1, 5, 6, 1⟩,
  ⟨32, 4, 1, 1, 2, 6, 1⟩,
  ⟨32, 4, 1, 1, 4, 6, 1⟩]

def rows34 : List Row := [
  ⟨34, 0, 1, 1, 1, 4, 1⟩,
  ⟨34, 1, 1, 1, 1, 4, 1⟩,
  ⟨34, 1, 1, 1, 3, 4, 1⟩,
  ⟨34, 2, 1, 1, 3, 4, 1⟩]

def rows38 : List Row := [
  ⟨38, 0, 1, 1, 1, 7, 1⟩,
  ⟨38, 1, 1, 1, 1, 6, 1⟩,
  ⟨38, 1, 1, 1, 1, 7, 3⟩,
  ⟨38, 1, 1, 1, 2, 3, 1⟩,
  ⟨38, 1, 1, 1, 2, 7, 1⟩,
  ⟨38, 1, 1, 1, 3, 3, 1⟩,
  ⟨38, 2, 1, 1, 1, 6, 12⟩,
  ⟨38, 2, 1, 1, 1, 7, 10⟩,
  ⟨38, 2, 1, 1, 2, 3, 7⟩,
  ⟨38, 2, 1, 1, 2, 7, 8⟩,
  ⟨38, 2, 1, 1, 3, 3, 4⟩,
  ⟨38, 2, 1, 1, 3, 7, 3⟩,
  ⟨38, 2, 1, 1, 4, 3, 1⟩,
  ⟨38, 2, 1, 1, 4, 7, 1⟩,
  ⟨38, 2, 1, 1, 5, 7, 2⟩,
  ⟨38, 2, 1, 1, 6, 3, 1⟩,
  ⟨38, 2, 1, 1, 7, 7, 1⟩,
  ⟨38, 3, 1, 1, 1, 6, 11⟩,
  ⟨38, 3, 1, 1, 1, 7, 11⟩,
  ⟨38, 3, 1, 1, 2, 3, 6⟩,
  ⟨38, 3, 1, 1, 2, 7, 11⟩,
  ⟨38, 3, 1, 1, 3, 3, 3⟩,
  ⟨38, 3, 1, 1, 3, 7, 4⟩,
  ⟨38, 3, 1, 1, 4, 3, 1⟩,
  ⟨38, 3, 1, 1, 4, 7, 2⟩,
  ⟨38, 3, 1, 1, 5, 7, 3⟩,
  ⟨38, 3, 1, 1, 6, 3, 1⟩,
  ⟨38, 3, 1, 1, 7, 7, 1⟩,
  ⟨38, 4, 1, 1, 1, 7, 3⟩,
  ⟨38, 4, 1, 1, 2, 7, 5⟩,
  ⟨38, 4, 1, 1, 3, 7, 1⟩,
  ⟨38, 4, 1, 1, 4, 7, 2⟩,
  ⟨38, 4, 1, 1, 5, 7, 1⟩,
  ⟨38, 5, 1, 1, 2, 7, 1⟩,
  ⟨38, 5, 1, 1, 4, 7, 1⟩]

def rows40 : List Row := [
  ⟨40, 0, 1, 1, 1, 4, 1⟩,
  ⟨40, 0, 1, 1, 1, 6, 1⟩,
  ⟨40, 0, 1, 1, 2, 2, 1⟩,
  ⟨40, 0, 1, 1, 2, 6, 1⟩,
  ⟨40, 0, 1, 1, 3, 2, 1⟩,
  ⟨40, 1, 1, 1, 1, 4, 10⟩,
  ⟨40, 1, 1, 1, 1, 6, 7⟩,
  ⟨40, 1, 1, 1, 2, 2, 6⟩,
  ⟨40, 1, 1, 1, 2, 6, 7⟩,
  ⟨40, 1, 1, 1, 3, 2, 4⟩,
  ⟨40, 1, 1, 1, 3, 6, 2⟩,
  ⟨40, 1, 1, 1, 4, 2, 1⟩,
  ⟨40, 1, 1, 1, 4, 6, 1⟩,
  ⟨40, 1, 1, 1, 5, 6, 1⟩,
  ⟨40, 1, 1, 1, 7, 6, 1⟩,
  ⟨40, 2, 1, 1, 1, 4, 9⟩,
  ⟨40, 2, 1, 1, 1, 6, 9⟩,
  ⟨40, 2, 1, 1, 2, 2, 5⟩,
  ⟨40, 2, 1, 1, 2, 6, 9⟩,
  ⟨40, 2, 1, 1, 3, 2, 3⟩,
  ⟨40, 2, 1, 1, 3, 6, 2⟩,
  ⟨40, 2, 1, 1, 4, 2, 1⟩,
  ⟨40, 2, 1, 1, 4, 6, 2⟩,
  ⟨40, 2, 1, 1, 5, 6, 2⟩,
  ⟨40, 2, 1, 1, 7, 6, 1⟩,
  ⟨40, 3, 1, 1, 1, 6, 3⟩,
  ⟨40, 3, 1, 1, 2, 6, 4⟩,
  ⟨40, 3, 1, 1, 4, 6, 2⟩,
  ⟨40, 3, 1, 1, 5, 6, 1⟩,
  ⟨40, 4, 1, 1, 2, 6, 1⟩,
  ⟨40, 4, 1, 1, 4, 6, 1⟩]

def rows44 : List Row := [
  ⟨44, 0, 1, 1, 1, 0, 1⟩,
  ⟨44, 1, 1, 1, 1, 0, 1⟩]

def rows48 : List Row := [
  ⟨48, 0, 1, 1, 1, 6, 1⟩,
  ⟨48, 1, 1, 1, 1, 6, 2⟩,
  ⟨48, 2, 1, 1, 1, 6, 1⟩]

def rows52 : List Row := [
  ⟨52, 0, 1, 1, 1, 6, 1⟩,
  ⟨52, 1, 1, 1, 1, 6, 2⟩,
  ⟨52, 2, 1, 1, 1, 6, 1⟩]
-- END EXTRACTED SIGNATURES

theorem block18 : (rows18.all enoughGap = true) ∧
    (rows18.map Row.multiplicity).sum = 1 ∧
    (rows18.map cap).foldr max 0 = 16 := by decide

theorem block20 : (rows20.all enoughGap = true) ∧
    (rows20.map Row.multiplicity).sum = 116 ∧
    (rows20.map cap).foldr max 0 = 17 := by decide

theorem block28 : (rows28.all enoughGap = true) ∧
    (rows28.map Row.multiplicity).sum = 58 ∧
    (rows28.map cap).foldr max 0 = 16 := by decide

theorem block32 : (rows32.all enoughGap = true) ∧
    (rows32.map Row.multiplicity).sum = 86 ∧
    (rows32.map cap).foldr max 0 = 17 := by decide

theorem block34 : (rows34.all enoughGap = true) ∧
    (rows34.map Row.multiplicity).sum = 4 ∧
    (rows34.map cap).foldr max 0 = 13 := by decide

theorem block38 : (rows38.all enoughGap = true) ∧
    (rows38.map Row.multiplicity).sum = 126 ∧
    (rows38.map cap).foldr max 0 = 18 := by decide

theorem block40 : (rows40.all enoughGap = true) ∧
    (rows40.map Row.multiplicity).sum = 100 ∧
    (rows40.map cap).foldr max 0 = 17 := by decide

theorem block44 : (rows44.all enoughGap = true) ∧
    (rows44.map Row.multiplicity).sum = 2 ∧
    (rows44.map cap).foldr max 0 = 10 := by decide

theorem block48 : (rows48.all enoughGap = true) ∧
    (rows48.map Row.multiplicity).sum = 4 ∧
    (rows48.map cap).foldr max 0 = 11 := by decide

theorem block52 : (rows52.all enoughGap = true) ∧
    (rows52.map Row.multiplicity).sum = 4 ∧
    (rows52.map cap).foldr max 0 = 11 := by decide

def rows : List Row :=
  rows18 ++ rows20 ++ rows28 ++ rows32 ++ rows34 ++ rows38 ++ rows40 ++ rows44 ++ rows48 ++ rows52

theorem all_bounds : rows.all enoughGap = true := by
  simp only [rows, List.all_append, block18.1, block20.1, block28.1, block32.1, block34.1, block38.1, block40.1, block44.1, block48.1, block52.1]
  rfl

set_option maxRecDepth 6000 in
theorem signature_counts : rows.length = 165 ∧ (rows.map Row.multiplicity).sum = 501 := by
  decide

/-- The odd-parity permission mask can be discarded in the final dyadic
test. This theorem quantifies over all eight assignments of the three bits. -/
theorem all_parities_three_short {r : Row} (hr : r ∈ rows) (o1 o2 o3 : Bool) :
    cost r o1 o2 o3 + 3 ≤ r.a + 1 := by
  have h := List.all_eq_true.mp all_bounds r hr
  have hc : cap r + 3 ≤ r.a + 1 := of_decide_eq_true h
  exact Nat.le_trans (Nat.add_le_add_right (cost_le_cap r o1 o2 o3) _) hc

theorem no_dyadic_equality {r : Row} (hr : r ∈ rows) (o1 o2 o3 : Bool) :
    cost r o1 o2 o3 ≠ r.a + 1 := by
  have := all_parities_three_short hr o1 o2 o3
  omega

#print axioms block20
#print axioms signature_counts
#print axioms all_parities_three_short
#print axioms no_dyadic_equality
end Erdos1052.FiveParity
