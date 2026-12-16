import EchoForestRedeem39
import EchoForestPrime39
import EchoForestTerminal39
import WideForestA6J2Q2939
import WideForestA6J2Q3039
import WideForestA7J2Q2239
import WideForestA7J2Q2339
import EchoForestA8J2Q2639
import EchoForestA8J2Q2739
import WideForestA9J2Q2239
import WideForestA9J2Q2339
import WideForestA10J2Q2239
import WideForestA10J2Q2339
import WideForestA11J2Q2439
import WideForestA11J2Q2539
import WideForestA12J2Q2639
import WideForestA12J2Q2739

/-! Adjacent genuine two-seam entrance charts. A kernel proof of the
modular inverse and all probes gives every denominator above onset,
not merely multiples of the entrance denominator. -/
namespace RectangularH3.Wide29.Forest39.Flow
open Raster
theorem line6 : ∀ q, 33≤q → Scaled 6 q (2*q+1) 1 (q-4) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have f : Progression 4 2 29 := A6J2Q29.checked.redeem rfl rfl rfl
  have g : Progression 4 2 30 := A6J2Q30.checked.redeem rfl rfl rfl
  exact every f g

#print axioms line6

theorem line7 : ∀ q, 26≤q → Scaled 7 q (2*q+1) 1 (q-5) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have f : Progression 5 2 22 := A7J2Q22.checked.redeem rfl rfl rfl
  have g : Progression 5 2 23 := A7J2Q23.checked.redeem rfl rfl rfl
  exact every f g

#print axioms line7

theorem line8 : ∀ q, 30≤q → Scaled 8 q (2*q+1) 1 (q-6) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have f : Progression 6 2 26 := A8J2Q26.checked.redeem rfl rfl rfl
  have g : Progression 6 2 27 := A8J2Q27.checked.redeem rfl rfl rfl
  exact every f g

#print axioms line8

theorem line9 : ∀ q, 26≤q → Scaled 9 q (2*q+1) 1 (q-7) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have f : Progression 7 2 22 := A9J2Q22.checked.redeem rfl rfl rfl
  have g : Progression 7 2 23 := A9J2Q23.checked.redeem rfl rfl rfl
  exact every f g

#print axioms line9

theorem line10 : ∀ q, 26≤q → Scaled 10 q (2*q+1) 1 (q-8) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have f : Progression 8 2 22 := A10J2Q22.checked.redeem rfl rfl rfl
  have g : Progression 8 2 23 := A10J2Q23.checked.redeem rfl rfl rfl
  exact every f g

#print axioms line10

theorem line11 : ∀ q, 28≤q → Scaled 11 q (2*q+1) 1 (q-9) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have f : Progression 9 2 24 := A11J2Q24.checked.redeem rfl rfl rfl
  have g : Progression 9 2 25 := A11J2Q25.checked.redeem rfl rfl rfl
  exact every f g

#print axioms line11

theorem line12 : ∀ q, 30≤q → Scaled 12 q (2*q+1) 1 (q-10) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have f : Progression 10 2 26 := A12J2Q26.checked.redeem rfl rfl rfl
  have g : Progression 10 2 27 := A12J2Q27.checked.redeem rfl rfl rfl
  exact every f g

#print axioms line12

theorem through12 {s : ℕ} (lo : 4≤s) (hi : s≤10) :
    ∀ q, 33≤q → Scaled (s+2) q (2*q+1) 1 (q-s) := by
  intro q hq
  by_cases z4 : s=4
  · subst s;exact line6 q (by omega)
  by_cases z5 : s=5
  · subst s;exact line7 q (by omega)
  by_cases z6 : s=6
  · subst s;exact line8 q (by omega)
  by_cases z7 : s=7
  · subst s;exact line9 q (by omega)
  by_cases z8 : s=8
  · subst s;exact line10 q (by omega)
  by_cases z9 : s=9
  · subst s;exact line11 q (by omega)
  have u : s=10 := by omega
  subst s
  exact line12 q (by omega)

#print axioms through12
end RectangularH3.Wide29.Forest39.Flow

