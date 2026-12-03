import Std

/-! Cross-multiplied identities for unitary-divisor proofs. All finite
products and sums below run through indices zero up to (but excluding) k.
The final squeeze takes the proven numerical bounds as explicit premises. -/
namespace Erdos1052.GlobalBudget

def prefixProd (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prefixProd f k * f k

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => prefixSum f k + f k

/-- Product cancellation on an arbitrarily long ray in the increasing-label
direction. The exponents h need not be constant or positive. -/
theorem chainTelescopes (x h : Nat → Nat) (k : Nat)
    (edge : ∀ i, i < k → x (i+1) + 1 = 2^(h i) * x i) :
    prefixProd (fun i => x (i+1)+1) k * x k =
      2^(prefixSum h k) * x 0 * prefixProd (fun i => x (i+1)) k := by
  induction k with
  | zero => simp [prefixProd, prefixSum]
  | succ k ih =>
    have old := ih (fun i hi => edge i (by omega))
    have last := edge k (Nat.lt_succ_self _)
    simp only [prefixProd, prefixSum, Nat.pow_add]
    rw [last]
    calc
      _ = 2^(h k) * (prefixProd (fun i => x (i+1)+1) k * x k) * x (k+1) := by ac_rfl
      _ = _ := by rw [old]; ac_rfl

def ray (b i : Nat) := 1 + 2^i*(b-1)

theorem dyadicStep (b i : Nat) : ray b (i+1)+1 = 2*ray b i := by
  simp only [ray, Nat.pow_succ, Nat.mul_add, Nat.mul_one]
  have h : 2^i*2*(b-1) = 2*(2^i*(b-1)) := by ac_rfl
  rw [h]
  omega

private theorem prefixOnes (k : Nat) : prefixSum (fun _ => 1) k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixSum, ih]

/-- The anchor is the full prime block b^t and the L other blocks are the
singleton labels ray b 1,...,ray b L. This is the cross-multiplied formula
for (1+b^(-t))*2^L*b/(ray b L). It includes L=0. -/
theorem anchoredRayAbundancy (b t L : Nat) (hb : 1 ≤ b) :
    ((b^t+1)*prefixProd (fun i => ray b (i+1)+1) L) * (b^t*ray b L) =
      ((b^t+1)*2^L*b) * (b^t*prefixProd (fun i => ray b (i+1)) L) := by
  have h := chainTelescopes (ray b) (fun _ => 1) L (fun i _ => by
    simpa using dyadicStep b i)
  have start : ray b 0 = b := by simp [ray]; omega
  rw [prefixOnes, start] at h
  calc
    _ = ((b^t+1)*b^t)*(prefixProd (fun i => ray b (i+1)+1) L * ray b L) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

theorem count_le_charge_sum (h : Nat → Nat) (k : Nat)
    (positive : ∀ i, i < k → 1 ≤ h i) : k ≤ prefixSum h k := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    have before := ih (fun i hi => positive i (by omega))
    have last := positive k (Nat.lt_succ_self _)
    simp only [prefixSum]
    omega

/-- The five-block contributes precisely one dyadic unit, including for
e=0 in this arithmetic identity. -/
theorem fiveBlockOddCofactor (e : Nat) :
    ∃ c, 5^e+1 = 2*(2*c+1) := by
  have h : 5^e % 4 = 1 := by rw [Nat.pow_mod]; simp
  exact ⟨5^e/4, by omega⟩

/-- k counts the other odd blocks, excluding 5. The equality is the
2-adic valuation identity with one known unit charged to the five-block. -/
theorem numberOutsideFive_le_binaryExponent (a k : Nat) (h : Nat → Nat)
    (positive : ∀ i, i < k → 1 ≤ h i) (budget : 1 + prefixSum h k = a+1) :
    k ≤ a := by
  have hcount := count_le_charge_sum h k positive
  omega

/-- Scalar last step of the two-budget criterion. T is the product of the
block sums, n is the candidate integer, E is excess ordinary multiplicity,
and D is its prime-product contribution. The strict inequalities isolate
the analytic estimates needed away from the finite boundary cases. -/
theorem weakBudgetSqueeze (a e B2 B5 E D n T : Nat)
    (twoBudget : a+1 ≤ B2) (fiveBudget : e ≤ B5)
    (collisionProduct : 3^E ≤ D)
    (factor : T = (2*n)*(2^(B2-(a+1))*5^(B5-e)*D))
    (collisionGap : 0 < E → T < (2*n)*3^E)
    (zeroGap : E=0 → T < (2*n)*2) :
    E=0 ∧ B2=a+1 ∧ B5=e ∧ D=1 ∧ T=2*n := by
  have pos2 : 0 < 2^(B2-(a+1)) := Nat.pow_pos (by decide)
  have pos5 : 0 < 5^(B5-e) := Nat.pow_pos (by decide)
  have posD : 0 < D := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) collisionProduct
  have hD : D ≤ 2^(B2-(a+1))*5^(B5-e)*D := Nat.le_mul_of_pos_left D (Nat.mul_pos pos2 pos5)
  have e0 : E=0 := by
    cases E with
    | zero => rfl
    | succ e1 =>
      have lower := Nat.mul_le_mul_left (2*n) (Nat.le_trans collisionProduct hD)
      rw [← factor] at lower
      exact False.elim ((Nat.not_lt_of_ge lower) (collisionGap (Nat.succ_pos _)))
  have mLt : 2^(B2-(a+1))*5^(B5-e)*D < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*n)
    rw [← factor]
    exact zeroGap e0
  have mPos := Nat.mul_pos (Nat.mul_pos pos2 pos5) posD
  have mOne : 2^(B2-(a+1))*5^(B5-e)*D = 1 := by omega
  have baseOne := Nat.eq_one_of_mul_eq_one_right mOne
  have aPow := Nat.pow_eq_one.mp (Nat.eq_one_of_mul_eq_one_right baseOne)
  have ePow := Nat.pow_eq_one.mp (Nat.eq_one_of_mul_eq_one_left baseOne)
  refine ⟨e0, by omega, by omega, Nat.eq_one_of_mul_eq_one_left mOne, ?_⟩
  simpa [mOne] using factor

#print axioms chainTelescopes
#print axioms dyadicStep
#print axioms anchoredRayAbundancy
#print axioms count_le_charge_sum
#print axioms fiveBlockOddCofactor
#print axioms numberOutsideFive_le_binaryExponent
#print axioms weakBudgetSqueeze
end Erdos1052.GlobalBudget
