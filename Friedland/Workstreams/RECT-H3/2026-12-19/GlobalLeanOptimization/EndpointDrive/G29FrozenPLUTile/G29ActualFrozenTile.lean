import G29ActualPaddedPilotFullRow
namespace RectangularH3.External.G29
noncomputable section
open scoped BigOperators Matrix
set_option maxRecDepth 18000
set_option exponentiation.threshold 500
set_option maxHeartbeats 12000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
/-- 10-bit base encoding of the fixed factor slice, not the product. -/
def plupilotWholeL : Nat := 0x165985ec700754a66842f8fe3709de931faa8841469e7b09c4223437f9699c5b4e836c574a34ab15aecc88
def plupilotWholeU : Array Nat := #[0x1d600ca2f9c939be2b4118667b3fd47c8398d01062c74325d0d8a861aeba8f545df59f359b5d2cb6d98ca108ae3a3b75dd40e67c889ad04c0cfb96, 0x861e93ade0140930719e4909c39a0307e94d1f4955ab9a1638deebe58fa630e0134afb5c54f5141f4502f8c7bc8bd3a0546a5695ee3edb57702056fa, 0x21bbf7836647e6d053f1d72f29ed7ec17df3e024ca908a051b3089d98e4f3ddc88cc7d424ef87219d10e36b122665c9100e6db0cc690adbbe0d67e042ed, 0x38dc67cfc36f07c25ecec6f66aa24715f9a94d9a24fc9ce2b217543784c50c00e810105388f7188dd4a3d14d6167ca2a208f91f074707a091d5c68751465f]

def packedFactorDigit (t j : Nat) : Nat := (t >>> (10*j)) % 1024

private theorem plupilot_L_below :
    ∀ k : Fin 35, packedFactorDigit plupilotWholeL k.val = plupilotL 0 k := by
  decide +kernel
private theorem plupilot_U_below :
    ∀ (k : Fin 35) (j : Fin 4),
      packedFactorDigit plupilotWholeU[j.val]! k.val = plupilotU k j := by
  decide +kernel

private theorem plupilot_L_above (j : Nat) (hj : 35 ≤ j) :
    packedFactorDigit plupilotWholeL j = 0 := by
  have hsmall : plupilotWholeL < 2^(10*35) := by decide +kernel
  have hpow : (2:Nat)^(10*35) ≤ 2^(10*j) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hj)
  rw [packedFactorDigit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hsmall hpow)]

theorem literal_plu_pilot_frozen (j : Fin 4) :
    (ordinaryMatrix01 0).submatrix (pivotRowPerm01 0) Fin.castSucc (plupilotI 0) (plupilotJ j) =
      ∑ k : Fin 1103, (packedFactorDigit plupilotWholeL k.val : F01) *
        (packedFactorDigit plupilotWholeU[j.val]! k.val : F01) := by
  rw [literal_plu_pilot_full_inner
    (fun k j => packedFactorDigit plupilotWholeU[j.val]! k.val) (fun k j => plupilot_U_below k j)]
  apply Finset.sum_congr rfl
  intro k _
  have h : plupilotLFull 0 k = packedFactorDigit plupilotWholeL k.val := by
    unfold plupilotLFull
    split
    · rename_i hk
      exact (plupilot_L_below ⟨k.val,hk⟩).symm
    · rename_i hk
      exact (plupilot_L_above k.val (by omega)).symm
  rw [h]

#print axioms literal_plu_pilot_frozen
end
end RectangularH3.External.G29
