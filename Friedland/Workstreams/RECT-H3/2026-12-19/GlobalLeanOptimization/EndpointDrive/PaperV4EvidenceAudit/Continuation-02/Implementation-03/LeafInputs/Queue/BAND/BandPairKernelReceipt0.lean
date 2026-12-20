import BandPairPilotKernelTables
import BandPairPilotRow0
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairNatSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0 + pairNatSum (fun i => f (i+1)) n

theorem fin_sum_eq_pairNatSum (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n, f i.val) = pairNatSum f n := by
  induction n generalizing f with
  | zero => simp [pairNatSum]
  | succ n ih =>
    rw [Fin.sum_univ_succ, pairNatSum]
    exact congrArg (f 0 + ·) (ih (fun i => f (i+1)))

def pilotPairMatrix : Matrix (Fin 135) (Fin 13 × Fin 13) (ZMod 1009) :=
  pairMatrix pilot1395.coordX pilot1395.coordY

theorem pairMatrix_mul_eq_zero_of_receipt
    (r : Fin 135) (f : Fin 34) (row : Array Nat)
    (hrow : ∀ i j : Fin 13, pilotPairMatrix r (i,j) =
        (row.getD (13*i.val+j.val) 0 : ZMod 1009))
    (hnum : pairNatSum (fun i => pairNatSum (fun j => row.getD (13*i+j) 0 *
        pairPilotNWord ((13*i+j)*34+f.val)) 13) 13 % 1009 = 0) :
    (pilotPairMatrix * pairPilotN) r f = 0 := by
  let v (i j : Nat) := row.getD (13*i+j) 0 * pairPilotNWord ((13*i+j)*34+f.val)
  have hsum : (∑ i : Fin 13, ∑ j : Fin 13, v i.val j.val) =
      pairNatSum (fun i => pairNatSum (v i) 13) 13 := by
    rw [← fin_sum_eq_pairNatSum 13 (fun i => pairNatSum (v i) 13)]
    apply Finset.sum_congr rfl
    intro i _
    exact fin_sum_eq_pairNatSum 13 (v i.val)
  calc
    _ = ((∑ i : Fin 13, ∑ j : Fin 13, v i.val j.val) : Nat) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, hrow, pairPilotN, v,
        Nat.cast_sum, Nat.cast_mul]
    _ = ((pairNatSum (fun i => pairNatSum (v i) 13) 13 : Nat) : ZMod 1009) :=
      congrArg (fun n : Nat => (n : ZMod 1009)) hsum
    _ = 0 := by
      rw [← ZMod.natCast_mod]
      exact congrArg (fun n : Nat => (n : ZMod 1009)) hnum

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem pairPilot_annihilation_cell0_receipt :
    (pilotPairMatrix * pairPilotN) 0 0 = 0 := by
  apply pairMatrix_mul_eq_zero_of_receipt 0 0 pairPilotRow0 literal_pair_pilot_row0
  have hrows : (∀ i : Fin 13, pairNatSum (fun j => pairPilotRow0.getD (13*i.val+j) 0 *
        pairPilotNWord ((13*i.val+j)*34)) 13 =
        (#[4603807,3558858,3721950,4009011,3223765,3765383,4362897,3016341,4091284,4997486,1510691,0,0] : Array Nat).getD i.val 0) := by
    intro i
    fin_cases i <;> decide +kernel
  have h : (∑ i : Fin 13, pairNatSum (fun j => pairPilotRow0.getD (13*i.val+j) 0 *
        pairPilotNWord ((13*i.val+j)*34)) 13) % 1009 = 0 := by
    simp_rw [hrows]
    decide +kernel
  rw [fin_sum_eq_pairNatSum 13 (fun i => pairNatSum (fun j => pairPilotRow0.getD (13*i+j) 0 * pairPilotNWord ((13*i+j)*34)) 13)] at h
  simpa only [Fin.val_zero, Nat.add_zero] using h
end RectangularH3.LowDeficit.BAND
