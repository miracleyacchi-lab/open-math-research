import G29ActualPaddedPilot
namespace RectangularH3.External.G29
noncomputable section
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def plupilotLFull (i : Fin 1) (k : Fin 1103) : Nat :=
  if h : k.val < 35 then plupilotL i ⟨k.val,h⟩ else 0

/-- All 1103 inner indices are accounted for, by vanishing of the tail of
the lower factor for this physical row. The upper factor outside the
35-entry prefix has no effect. -/
theorem literal_plu_pilot_full_inner
    (u : Fin 1103 → Fin 4 → Nat)
    (hu : ∀ (k : Fin 35) j, u (Fin.castAdd 1068 k) j = plupilotU k j)
    (i : Fin 1) (j : Fin 4) :
    (ordinaryMatrix01 0).submatrix (pivotRowPerm01 0) Fin.castSucc
      (plupilotI i) (plupilotJ j) =
    ∑ k, (plupilotLFull i k : F01)*(u k j : F01) := by
  rw [Fin.sum_univ_add (a:=35) (b:=1068)]
  have hprefix : (∑ k : Fin 35,
      (plupilotLFull i (Fin.castAdd 1068 k) : F01)*(u (Fin.castAdd 1068 k) j : F01)) =
      ∑ k, (plupilotL i k : F01)*(plupilotU k j : F01) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hu]
    simp [plupilotLFull,k.isLt]
  have htail : (∑ k : Fin 1068,
      (plupilotLFull i (Fin.natAdd 35 k) : F01)*(u (Fin.natAdd 35 k) j : F01)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [plupilotLFull]
  rw [hprefix, htail, add_zero]
  exact literal_plu_pilot i j

#print axioms literal_plu_pilot_full_inner
end
end RectangularH3.External.G29
