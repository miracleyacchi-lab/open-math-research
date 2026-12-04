import Std

namespace Erdos1052.SmallPrimeCapacity

/-- Number of entries congruent to -1 modulo three, counted with multiplicity. -/
def minusCount : List Nat → Nat
  | [] => 0
  | r :: rs => (if r % 3 = 2 then 1 else 0) + minusCount rs

theorem two_pow_residue (n : Nat) :
    2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases hn : n % 2 = 0
    · have hn' : (n+1) % 2 ≠ 0 := by omega
      simp [hn, hn']
    · have hn' : (n+1) % 2 = 0 := by omega
      simp [hn, hn']

theorem five_pow_residue (n : Nat) : 5 ^ n % 3 = 2 ^ n % 3 := by
  rw [Nat.pow_mod 5 n 3]

theorem product_sign (xs : List Nat) (units : ∀ x ∈ xs, x % 3 ≠ 0) :
    xs.prod % 3 = 2 ^ minusCount xs % 3 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := units x (by simp)
    have htail : ∀ y ∈ xs, y % 3 ≠ 0 := by
      intro y hy
      exact units y (by simp [hy])
    simp only [List.prod_cons, minusCount, Nat.pow_add, Nat.mul_mod x xs.prod 3,
      Nat.mul_mod (2 ^ (if x % 3 = 2 then 1 else 0)) (2 ^ minusCount xs) 3,
      ih htail]
    by_cases hx2 : x % 3 = 2
    · simp [hx2]
    · have hx1 : x % 3 = 1 := by omega
      simp [hx1]

/-- Local row of a collision-free forest, or any factorization with
    all listed ordinary factors coprime to three. -/
theorem row_sign (p h w : Nat) (children : List Nat)
    (row : p+1 = 2^h * 5^w * children.prod)
    (units : ∀ x ∈ children, x % 3 ≠ 0) :
    (p+1) % 3 = if (h+w+minusCount children) % 2 = 0 then 1 else 2 := by
  rw [← two_pow_residue, row, Nat.pow_add, Nat.pow_add]
  rw [Nat.mul_mod (2^h*5^w) children.prod 3, Nat.mul_mod (2^h) (5^w) 3,
      five_pow_residue, product_sign children units]
  rw [Nat.mul_mod (2^h*2^w) (2^minusCount children) 3, Nat.mul_mod (2^h) (2^w) 3]

theorem residue_one_row (p h w : Nat) (children : List Nat)
    (row : p+1 = 2^h * 5^w * children.prod)
    (hp : p % 3 = 1) (units : ∀ x ∈ children, x % 3 ≠ 0) :
    (h+w+minusCount children) % 2 = 1 := by
  have hr := row_sign p h w children row units
  split at hr <;> omega

theorem minusCount_zero_of_residue_one (xs : List Nat) (one : ∀ x ∈ xs, x % 3 = 1) :
    minusCount xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := one x (by simp)
    have htail : ∀ y ∈ xs, y % 3 = 1 := by
      intro y hy
      exact one y (by simp [hy])
    simp [minusCount, hx, ih htail]

theorem odd_e_ordinary_parity (p h w : Nat) (children : List Nat)
    (row : p+1 = 2^h * 5^w * children.prod)
    (hp : p % 3 = 1) (one : ∀ x ∈ children, x % 3 = 1) : (h+w) % 2 = 1 := by
  have hparity := residue_one_row p h w children row hp (by
    intro x hx
    rw [one x hx]
    decide)
  simpa [minusCount_zero_of_residue_one children one] using hparity

/-- If no ordinary row can supply three and its prime exceeds three, its
    residue is one. Primality is expressed by the elementary divisor property. -/
theorem forced_residue (p : Nat) (above : 3 < p)
    (primeDiv : ∀ d, d ∣ p → d = 1 ∨ d = p) (avoid : ¬ 3 ∣ p+1) :
    p % 3 = 1 := by
  have nonzero : p%3 ≠ 0 := by
    intro h
    have hd := primeDiv 3 (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hn : (p+1)%3 ≠ 0 := by
    intro h
    exact avoid (Nat.dvd_iff_mod_eq_zero.mpr h)
  omega

/-- When an ordinary row supplies the unique three, its label is 2 or 5
    modulo nine. The second three excluded by capacity is essential. -/
theorem exceptional_mod_nine (p : Nat) (three : 3 ∣ p+1) (single : ¬ 9 ∣ p+1) :
    p%9=2 ∨ p%9=5 := by
  have h1 := Nat.mod_eq_zero_of_dvd three
  have h2 : (p+1)%9 ≠ 0 := fun h => single (Nat.dvd_iff_mod_eq_zero.mpr h)
  omega

/-- A source already consuming a unit of capacity one leaves every
    ordinary charging entry zero. The bound counts exponents, not just suppliers. -/
theorem source_exhausts (source : Nat) (xs : List Nat) (hpos : 0 < source)
    (hcap : source + xs.sum ≤ 1) : ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons] at hcap
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · omega
    · exact ih (by omega) y h

theorem at_most_one_charged (s u v rest : Nat) (total : s+u+v+rest ≤ 1) :
    u=0 ∨ v=0 := by omega

def suppliers : List Nat → Nat
  | [] => 0
  | c :: cs => (if c = 0 then 0 else 1) + suppliers cs

theorem supplier_count_le_total (xs : List Nat) : suppliers xs ≤ xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [suppliers, List.sum_cons]
    split <;> omega

/-- Sum over selected small target primes. The i-th column lists all
    incoming ordinary-row valuations at that target. The remaining capacity
    is represented by `cap`, so direct-source contributions can be removed first. -/
theorem small_prime_packing (columns : List (List Nat × Nat))
    (cap : ∀ col ∈ columns, col.1.sum ≤ col.2) :
    (columns.map (fun col => suppliers col.1)).sum ≤ (columns.map Prod.snd).sum := by
  induction columns with
  | nil => decide
  | cons col cols ih =>
    have hc := cap col (by simp)
    have ht : ∀ c ∈ cols, c.1.sum ≤ c.2 := by
      intro c h
      exact cap c (by simp [h])
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.le_trans (supplier_count_le_total col.1) hc) (ih ht)

theorem five_source_occupies_three (e : Nat) (odd : e%2=1) : (5^e+1)%3=0 := by
  rw [Nat.add_mod, five_pow_residue, two_pow_residue]
  simp [show e%2 ≠ 0 by omega]

theorem three_ordinary_exception : (3%3=0) ∧ ((2+0)%2=0) ∧
    (3+1=2^2*5^0) := by decide

#print axioms row_sign
#print axioms odd_e_ordinary_parity
#print axioms source_exhausts
#print axioms small_prime_packing
#print axioms five_source_occupies_three
#print axioms three_ordinary_exception

end Erdos1052.SmallPrimeCapacity
