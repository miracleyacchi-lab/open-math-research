import Std

/-! Arithmetic core of the obstruction from omitting the first possible
Mersenne leaf. The integer-exponent spacing and the product orientation
are explicit hypotheses at the graph-to-arithmetic bridge. -/
namespace Erdos1052.MersennePlateau

def dyad : Nat → Rat
  | 0 => 1
  | n+1 => (1/2 : Rat) * dyad n

theorem dyad_pos (n : Nat) : 0 < dyad n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [dyad]; grind

theorem dyad_anti {i j : Nat} (h : i ≤ j) : dyad j ≤ dyad i := by
  induction h with
  | refl => exact Rat.le_refl
  | @step k _ ih =>
    have := dyad_pos k
    simp only [dyad]
    grind

/-- The least permitted exponent is m; each subsequent exponent is at
least two larger than its predecessor. -/
def Separated : Nat → List Nat → Prop
  | _, [] => True
  | m, h :: hs => m ≤ h ∧ Separated (h+2) hs

def mass : List Nat → Rat
  | [] => 0
  | h :: hs => 2*dyad h + mass hs

def complements : List Nat → Rat
  | [] => 1
  | h :: hs => (1-2*dyad h) * complements hs

theorem mass_and_product (hs : List Nat) (m : Nat) (hm : 2 ≤ m)
    (order : Separated m hs) :
    0 ≤ mass hs ∧ 3*mass hs ≤ 8*dyad m ∧ 1-mass hs ≤ complements hs := by
  induction hs generalizing m with
  | nil =>
    have := dyad_pos m
    simp only [mass, complements]
    grind
  | cons h hs ih =>
    obtain ⟨lo,tail⟩ := order
    obtain ⟨tailNonneg,tailMass,tailBound⟩ := ih (h+2) (by omega) tail
    have nonneg := dyad_pos h
    have below := dyad_anti lo
    have near := dyad_anti (i:=2) (j:=h) (by omega)
    have two : dyad 2 = (1/4 : Rat) := by simp only [dyad]; grind
    rw [two] at near
    have weight : 0 ≤ 1-2*dyad h := by grind
    have mulBound := Rat.mul_le_mul_of_nonneg_left tailBound weight
    have cross := Rat.mul_nonneg (Rat.le_of_lt nonneg) tailNonneg
    simp only [dyad] at tailMass
    simp only [mass, complements]
    grind

/-- If the new leaves omit exponent a+1 then their exponents are at least
a+2 with gaps at least two. Even their combined maximal chain factors
cannot reach the abundance required by a plateau from a to A≥3a. -/
theorem missing_first_leaf (a A : Nat) (ha : 3 ≤ a) (hA : 3*a ≤ A)
    (hs : List Nat) (order : Separated (a+2) hs) :
    1 + dyad A < (1 + dyad a) * complements hs := by
  obtain ⟨positive,total,productBound⟩ := mass_and_product hs (a+2) (by omega) order
  have tiny := dyad_anti (i:=3) (j:=a) ha
  have threshold : dyad 3 = (1/8 : Rat) := by simp only [dyad]; grind
  rw [threshold] at tiny
  have small := dyad_anti (i:=a+3) (j:=A) (by omega)
  have pos := dyad_pos a
  have weight : 0 ≤ 1 + dyad a := by grind
  have rhs := Rat.mul_le_mul_of_nonneg_left productBound weight
  have scaled := Rat.mul_le_mul_of_nonneg_right tiny positive
  simp only [dyad] at total small
  grind

/-- An unrestricted bound on the Mersenne-chain product must be at least
the target. This implies that the displayed missing-leaf hypotheses fail. -/
theorem no_plateau_with_missing_leaf (a A : Nat) (ha : 3 ≤ a) (hA : 3*a ≤ A)
    (hs : List Nat) (order : Separated (a+2) hs) :
    ¬ (1 + dyad a) * complements hs ≤ 1 + dyad A :=
  Rat.not_le.mpr (missing_first_leaf a A ha hA hs order)

/-- If the first leaf is present but has no minimal parent, its entire
chain costs at most the reciprocal of 1-3x/4. Omitting the next possible
Mersenne leaf leaves the other exponents spaced out from a+5. -/
theorem second_alternative (a A : Nat) (ha : 3 ≤ a) (hA : 3*a ≤ A)
    (hs : List Nat) (order : Separated (a+5) hs) :
    1 + dyad A <
    (1 + dyad a) * ((1 - (3/4 : Rat)*dyad a) * complements hs) := by
  obtain ⟨positive,total,productBound⟩ := mass_and_product hs (a+5) (by omega) order
  have tiny := dyad_anti (i:=3) (j:=a) ha
  have threshold : dyad 3 = (1/8 : Rat) := by simp only [dyad]; grind
  rw [threshold] at tiny
  have small := dyad_anti (i:=a+6) (j:=A) (by omega)
  have pos := dyad_pos a
  have first : 0 ≤ 1 - (3/4 : Rat)*dyad a := by grind
  have piece := Rat.mul_le_mul_of_nonneg_left productBound first
  have cross := Rat.mul_nonneg (Rat.le_of_lt pos) positive
  have joined : 1 - ((3/4 : Rat)*dyad a + mass hs) ≤
       (1 - (3/4 : Rat)*dyad a) * complements hs := by grind
  have weight : 0 ≤ 1 + dyad a := by grind
  have rhs := Rat.mul_le_mul_of_nonneg_left joined weight
  have nonneg : 0 ≤ (3/4 : Rat)*dyad a + mass hs := by grind
  have scaled := Rat.mul_le_mul_of_nonneg_right tiny nonneg
  simp only [dyad] at total small
  grind

#print axioms mass_and_product
#print axioms no_plateau_with_missing_leaf
#print axioms second_alternative

end Erdos1052.MersennePlateau
