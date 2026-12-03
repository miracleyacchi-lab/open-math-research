/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib

/-! Arithmetic proof candidates for the periodic-multiplier argument.
The finite graph certificate, periodic orbit return, and actual forest
lifting are separate mathematical arguments. Kernel check pending. -/
namespace ResearchVerification

namespace Erdos1052PeriodicAffine

def run (ms : List ℤ) (x : ℤ) : ℤ :=
  ms.foldl (fun z m => m*z-1) x

theorem run_cons (m x : ℤ) (ms : List ℤ) :
    run (m :: ms) x = run ms (m*x-1) := rfl

theorem run_difference (ms : List ℤ) (x y : ℤ) :
    run ms x - run ms y = ms.prod * (x-y) := by
  induction ms generalizing x y with
  | nil => simp [run]
  | cons m ms ih =>
    rw [run_cons, run_cons, ih, List.prod_cons]
    ring

theorem run_affine (ms : List ℤ) (x : ℤ) :
    run ms x = ms.prod * x + run ms 0 := by
  have h := run_difference ms x 0
  simp only [sub_zero] at h
  linarith

theorem affine_compose (A B C D x : ℤ) :
    C*(A*x-B)-D = (C*A)*x-(C*B+D) := by ring

theorem run_congruent (ms : List ℤ) (x y d k : ℤ)
    (h : x-y = d*k) : run ms x - run ms y = d*(ms.prod*k) := by
  rw [run_difference, h]
  ring

#print axioms run_cons
#print axioms run_difference
#print axioms run_affine
#print axioms affine_compose
#print axioms run_congruent
end Erdos1052PeriodicAffine

end ResearchVerification
