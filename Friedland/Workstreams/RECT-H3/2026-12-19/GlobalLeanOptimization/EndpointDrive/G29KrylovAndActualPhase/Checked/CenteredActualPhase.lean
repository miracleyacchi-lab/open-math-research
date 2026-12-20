import CenteredPhasePrimitive

namespace RectangularH3.Centered.PhasePrimitive

def criticalSlack (a b c r : ℕ) : ℕ :=
  r*(a+b+c-2)-a*b*c

theorem gcd_dvd_criticalSlack (a b c r : ℕ) :
    Nat.gcd a r ∣ criticalSlack a b c r := by
  unfold criticalSlack
  exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right a r) _)
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left a r) b) c)

/-- Original paired-packet signedPrefix summand, at donor i and receiver i+2.
The subtraction is signed, as in centered.py. -/
def pairedDiscrepancy (a b c r i : ℕ) : ℤ :=
  let M := fun j => (floorStep a r j : ℤ)
  let u := M i
  let v := M (i+1)
  let w := M (i+2)
  u*(u+v-b) - ((b-w)*(c-w-v)-r+w+v) -
    (floorStep a (criticalSlack a b c r) (i+2) : ℤ)

theorem pairedDiscrepancy_period {a b c r : ℕ} (ha : 0<a) (i : ℕ) :
    pairedDiscrepancy a b c r (i+a/(Nat.gcd a r)) =
      pairedDiscrepancy a b c r i := by
  let p := a / Nat.gcd a r
  have hp (j : ℕ) := roster_slack_shared_period ha (gcd_dvd_criticalSlack a b c r) j
  have h₁ : (i+p)+1=(i+1)+p := by omega
  have h₂ : (i+p)+2=(i+2)+p := by omega
  change pairedDiscrepancy a b c r (i+p) = _
  dsimp only [pairedDiscrepancy]
  rw [h₁,h₂,(hp i).1,(hp (i+1)).1,(hp (i+2)).1,(hp (i+2)).2]

/-- The exact signed centered target produces one packet choice per
gcd orbit. Balance is separately verified by the original cyclic sum. -/
theorem pairedCenteredTarget_period {a b c r : ℕ} (ha : 0<a)
    (balance : signedPrefix (pairedDiscrepancy a b c r) a = 0)
    (shift : ℤ) (i : ℕ) :
    signedPrefix (pairedDiscrepancy a b c r) (i+a/(Nat.gcd a r)+1)+shift =
      signedPrefix (pairedDiscrepancy a b c r) (i+1)+shift := by
  let g := Nat.gcd a r
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hz : signedPrefix (pairedDiscrepancy a b c r) (g*(a/g)) = 0 := by
    rwa [Nat.mul_div_cancel' hga]
  exact balanced_shifted_primitive_period hg (pairedDiscrepancy_period ha) hz shift i

#print axioms pairedDiscrepancy_period
#print axioms pairedCenteredTarget_period
end RectangularH3.Centered.PhasePrimitive
