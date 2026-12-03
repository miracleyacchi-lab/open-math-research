import Std

namespace Erdos1052.EndpointCofactor

/-- For an odd number of selected positive-charge tips, k+1 is the
    multiple of the charge modulus M. -/
theorem oddCofactor (k n M : Nat) (h : k+1=n*M)
    (hk : k%12=6) (hM : M%12=1) : 7*M ≤ k+1 := by
  have hmod := congrArg (fun u : Nat => u % 12) h
  change (k+1)%12=(n*M)%12 at hmod
  rw [Nat.add_mod, Nat.mul_mod, hk, hM] at hmod
  simp at hmod
  have lower : 7 ≤ n := by omega
  simpa [h] using Nat.mul_le_mul_right M lower

/-- For an even number of selected tips, k is one more than a multiple of M. -/
theorem evenCofactor (k n M : Nat) (h : k=n*M+1)
    (hk : k%12=6) (hM : M%12=1) : 5*M+1 ≤ k := by
  have hmod := congrArg (fun u : Nat => u % 12) h
  change k%12=(n*M+1)%12 at hmod
  rw [Nat.add_mod, Nat.mul_mod, hk, hM] at hmod
  simp at hmod
  have lower : 5 ≤ n := by omega
  rw [h]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right M lower) 1

/-- Reduction after removing the forced 2 and 3. -/
theorem complementResidue (Q : Nat) (h : (6*Q)%25=1 ∨ (6*Q)%25=24) :
    Q%25=21 ∨ Q%25=4 := by omega

#print axioms oddCofactor
#print axioms evenCofactor
#print axioms complementResidue
end Erdos1052.EndpointCofactor
