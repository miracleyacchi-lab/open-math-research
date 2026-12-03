import Std

/-! Exact finite computations for the 10000-slope bound. The certificate uses
ordinary natural-number powers, division and remainders, with no primality
test and no native-code decision oracle. -/
namespace Erdos1052.DigitCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000

def signedParts (q : Nat) : Nat × Nat :=
  let whole := 2 ^ q
  let half := 2 ^ ((q+1)/2)
  if q % 8 == 1 then (whole + 1 - half, (whole + 1 + half)/5)
  else (whole + 1 + half, (whole + 1 - half)/5)

/-- The modulus is 125 or 625 in the lower interval. -/
def lowMod (q : Nat) : Nat := if 125 * 10000 ≤ 36*q then 625 else 125

/-- Both signs for the companion factor are allowed. -/
def signsAgree (n p m : Nat) : Bool := n % m == p % m || (n+p) % m == 0

def hasCandidate (q m k : Nat) (testDivisor : Bool) : Bool :=
  let (n,d) := signedParts q
  let p := 1+12*k*q
  d % m == m-1 && signsAgree n p m && (!testDivisor || n % p == 0)

/-- Kernel evaluation across k = 1,...,238 sharing the two large integers. -/
def checkAllK (q m : Nat) (testDivisor : Bool) : Bool :=
  let (n,d) := signedParts q
  if d % m != m-1 then true
  else (List.range 238).all fun j =>
    let p := 1+12*(j+1)*q
    !(signsAgree n p m && (!testDivisor || n % p == 0))

theorem checkAllK_sound (q m k : Nat) (dcheck : Bool)
    (checked : checkAllK q m dcheck = true) (hk : 1 ≤ k) (hk' : k ≤ 238) :
    hasCandidate q m k dcheck = false := by
  unfold checkAllK at checked
  unfold hasCandidate
  cases parts : signedParts q with
  | mk n d =>
    simp only [parts] at checked
    by_cases hd : d % m = m-1
    · simp [hd] at checked
      have h := checked (k-1) (by omega)
      have restore : k-1+1 = k := by omega
      rw [restore] at h
      by_cases hs : signsAgree n (1+12*k*q) m = true
      · simp_all
      · simp [hd, hs]
    · simp [hd]

def residues : List Nat := [67, 3649]

/-- All ten representatives modulo 25000 at depth 5. -/
theorem highCheck :
    (residues.all fun r => (List.range 5).all fun i =>
       checkAllK (r+5000*i) 3125 false) = true := by decide

/-- All members of the exceptional residues in (10000,173611]. -/
theorem lowCheck :
    (residues.all fun r => (List.range 35).all fun i =>
       let q := r+5000*i
       if 10000 < q ∧ q ≤ 173611 then checkAllK q (lowMod q) true
       else true) = true := by decide

/-- A residue modulo 5000 belongs to the complete two-class enumeration. -/
private theorem residue_mem (q : Nat) (hc : q % 5000 = 67 ∨ q % 5000 = 3649) :
    q % 5000 ∈ residues := by
  rcases hc with h | h <;> simp [residues, h]

/-- Every index in the lower interval and every allowed k fail the exact tests. -/
theorem excludeLow (q k : Nat) (hc : q % 5000 = 67 ∨ q % 5000 = 3649)
    (hlo : 10000 < q) (hhi : q ≤ 173611) (hk : 1 ≤ k) (hk' : k ≤ 238) :
    hasCandidate q (lowMod q) k true = false := by
  have hi : q / 5000 < 35 := by omega
  have h1 := List.all_eq_true.mp lowCheck (q % 5000) (residue_mem q hc)
  have h2 := List.all_eq_true.mp h1 (q / 5000) (List.mem_range.mpr hi)
  have out : checkAllK q (lowMod q) true = true := by
    simpa [Nat.mod_add_div, hlo, hhi] using h2
  exact checkAllK_sound _ _ _ _ out hk hk'

/-- Every representative modulo 25000 and every allowed k fail at depth five
even before testing whether p divides the uncharged part. -/
theorem excludeHighRepresentative (q k : Nat)
    (hc : q % 5000 = 67 ∨ q % 5000 = 3649) (hhi : q < 25000)
    (hk : 1 ≤ k) (hk' : k ≤ 238) : hasCandidate q 3125 k false = false := by
  have hi : q / 5000 < 5 := by omega
  have h1 := List.all_eq_true.mp highCheck (q % 5000) (residue_mem q hc)
  have h2 := List.all_eq_true.mp h1 (q / 5000) (List.mem_range.mpr hi)
  have out : checkAllK q 3125 false = true := by
    simpa [Nat.mod_add_div] using h2
  exact checkAllK_sound _ _ _ _ out hk hk'

#print axioms excludeLow
#print axioms excludeHighRepresentative
#print axioms highCheck
#print axioms lowCheck
#print axioms checkAllK_sound

private theorem repeat_power (m a j n : Nat) (hj : 2^j % m = 1) (hm : 1 < m) :
    2^(a + j*n) % m = 2^a % m := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2^j) n, hj, Nat.one_pow]
  simp [Nat.mod_eq_of_lt hm]
private theorem pair_residues (q : Nat) :
    2^q % 15625 = 2^(q%25000) % 15625 ∧
    2^((q+1)/2) % 15625 = 2^((q%25000+1)/2) % 15625 := by
  have eq := Nat.mod_add_div q 25000
  constructor
  · have rep := repeat_power 15625 (q%25000) 25000 (q/25000) (by decide) (by decide)
    rw [eq] at rep
    exact rep
  · have e2 : (q%25000+1)/2 + 12500*(q/25000) = (q+1)/2 := by omega
    exact e2 ▸ repeat_power 15625 ((q%25000+1)/2) 12500 (q/25000) (by decide) (by decide)
private theorem plus_minus (x y X Y : Nat)
    (hy : y ≤ x) (hY : Y ≤ X) (hx : x%15625 = X%15625) (hh : y%15625=Y%15625) :
    (x+1-y)%3125=(X+1-Y)%3125 ∧ (x+1+y)%3125=(X+1+Y)%3125 ∧
    (x+1-y)/5%3125 = (X+1-Y)/5%3125 ∧ (x+1+y)/5%3125 = (X+1+Y)/5%3125 := by
  omega

private theorem highPartPeriod (q : Nat) :
    (signedParts q).1 % 3125 = (signedParts (q%25000)).1 % 3125 ∧
    (signedParts q).2 % 3125 = (signedParts (q%25000)).2 % 3125 := by
  obtain ⟨hw, hh⟩ := pair_residues q
  have mono (i : Nat) : 2^((i+1)/2) ≤ 2^i :=
    Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨mn, pl, md, pd⟩ := plus_minus _ _ _ _ (mono q) (mono (q%25000)) hw hh
  have h8 : (q%25000)%8=q%8 := Nat.mod_mod_of_dvd _ (by decide)
  by_cases c : q%8=1
  · simpa [signedParts, h8, c] using And.intro mn pd
  · simpa [signedParts, h8, c] using And.intro pl md

theorem highCandidatePeriod (q k : Nat) :
    hasCandidate q 3125 k false = hasCandidate (q%25000) 3125 k false := by
  obtain ⟨hn, hd⟩ := highPartPeriod q
  have hp : (1+12*k*q)%3125=(1+12*k*(q%25000))%3125 := by
    rw [Nat.add_mod, Nat.add_mod 1 (12*k*(q%25000)), Nat.mul_mod (12*k) q,
      Nat.mul_mod (12*k) (q%25000), Nat.mod_mod_of_dvd _ (by decide : 3125 ∣ 25000)]
  cases sa : signedParts q with
  | mk n d =>
    cases sb : signedParts (q%25000) with
    | mk N D =>
      simp [sa,sb] at hn hd
      have hsum : (n+(1+12*k*q)) % 3125 = (N+(1+12*k*(q%25000))) % 3125 := by
        rw [Nat.add_mod, Nat.add_mod N, hn, hp]
      simp [hasCandidate,sa,sb,signsAgree,hd,hp,hn,hsum]

/-- Every positive integer of either residual class fails the high-modulus
candidate test for 1 ≤ k ≤ 238. No upper cutoff on q is assumed. -/
theorem excludeHigh (q k : Nat) (hc : q % 5000 = 67 ∨ q % 5000 = 3649)
    (hk : 1 ≤ k) (hk' : k ≤ 238) : hasCandidate q 3125 k false = false := by
  rw [highCandidatePeriod]
  apply excludeHighRepresentative _ _ _ (Nat.mod_lt _ (by decide)) hk hk'
  simpa [Nat.mod_mod_of_dvd _ (by decide : 5000 ∣ 25000)] using hc

#print axioms highCandidatePeriod
#print axioms excludeHigh

end Erdos1052.DigitCertificate
