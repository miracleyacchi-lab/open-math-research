import G29TemporalStates1248
import G29Small01Tail0
import G29Temporal32At552_01L

namespace RectangularH3.Krylov.G29Temporal32At552_01L
open RectangularH3.External.G29.Small01.Bank0 RectangularH3.Krylov Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 5000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem rows_facts (hmatch : ∀ i : Fin remain, rowMass 16 (getRow i.val) =
    ∑ j, exactScaledNat i j * X j.val) (i : Fin remain) :
    (∑ j : Fin remain, exactScaledNat i j * X j.val) = getState i.val / B + 1009*getCarry i.val ∧
    getState i.val &&& stateMask = getState i.val ∧
    getCarry i.val &&& carryMask = getCarry i.val ∧
    getState i.val % B = getFirst i.val ∧
    getState i.val / lim = getLast i.val := by
  have hb : rowOK i.val = true :=
    List.all_eq_true.mp checked_rows _ (List.mem_range.mpr i.isLt)
  have h := of_decide_eq_true (show decide (_) = true from hb)
  rw [hmatch i] at h
  exact h

private theorem lane_state_mask : ∀ i : Fin 33, digit B stateMask i.val ≤ 1023 := by decide +kernel
private theorem lane_carry_mask : ∀ i : Fin 32, digit B carryMask i.val ≤ 2^22-1 := by decide +kernel
def localInitial1248 (j : Fin remain) : ZMod 1009 := getFirst j.val
theorem local_states552_of_row_match1248 (hmatch : ∀ i : Fin remain, rowMass 16 (getRow i.val) =
    ∑ j, exactScaledNat i j * X j.val) :
    ∀ k ≤ 32, (fun j : Fin remain => (digit B (getState j.val) k : ZMod 1009)) =
      (exactScaled^k).mulVec localInitial1248 := by
  have hcast := exactScaled_eq
  rw [← hcast]
  have h := temporal_states_of_tapes_1248 (n:=remain) (m:=32) (start:=0)
    (by decide) exactScaledNat exactSupport
    (fun j => getState j.val) (fun j => getCarry j.val)
    localInitial1248 exactScaledNat_bound exactScaledNat_zero
    (fun j => Nat.mod_lt _ (by decide))
    (fun j => Nat.mod_lt _ (by decide))
    (fun k hk j => lane_bound_of_mask (rows_facts hmatch j).2.1 (lane_state_mask ⟨k,by omega⟩))
    (fun k hk j => lane_bound_of_mask (rows_facts hmatch j).2.2.1 (lane_carry_mask ⟨k,hk⟩))
    (fun j => by
      have hj := congrArg (fun v : ℕ => (v : ZMod 1009)) ((rows_facts hmatch j).2.2.2.1)
      simpa [localInitial1248,digit,B,Matrix.one_mulVec] using hj)
    (fun i => by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
        rw [exactScaledNat_zero i j hj, zero_mul])]
      exact (rows_facts hmatch i).1)
  
  simpa only [Nat.zero_add, B] using h

#print axioms local_states552_of_row_match1248
end
end RectangularH3.Krylov.G29Temporal32At552_01L
