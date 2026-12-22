import BandActualFront

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def raw91seed1 : EndpointInput := ⟨13,13,91,35,1,0,34,1001⟩

def pair91seed1 : Matrix (Fin 134) (Fin 13 × Fin 13) (ZMod 1009) :=
  pairMatrix raw91seed1.coordX raw91seed1.coordY

def donor91win0 : Fin 134 := ⟨91,by decide⟩

theorem input91seed1_shape1741 :
    raw91seed1.inScope = true ∧ raw91seed1.r = 134 ∧
    raw91seed1.f = 11 ∧ raw91seed1.windowCount = 42 ∧
    raw91seed1.winStart 0 = 0 ∧ raw91seed1.winEnd 0 = 3 := by
  decide +kernel

theorem literal_pair91seed1_zero1741
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
    (k : Fin 91) :
    pair91seed1.mulVec (fun q => u (q.1,q.2,k)) = 0 :=
  actual_pair_equations raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ u h k

theorem literal_initial91seed1_zero1741
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
    (k : Fin 91) :
    (∀ i : Fin 13, (∑ j : Fin 13, raw91seed1.coordY (Fin.castLE (by decide : 91 ≤ 134) k) j * u (i,j,k)) = 0) ∧
    (∀ j : Fin 13, (∑ i : Fin 13, raw91seed1.coordX (Fin.castLE (by decide : 91 ≤ 134) k) i * u (i,j,k)) = 0) :=
  initial_literal_slice_equations raw91seed1 (by decide) u h k

theorem literal_donor91win0_coord1741 (k : Fin 91) :
    raw91seed1.coordZ donor91win0 k =
      if k.val < 3 then (raw91seed1.bandWeight 0 k.val : ZMod 1009) else 0 := by
  simp [EndpointInput.coordZ, donor91win0, raw91seed1, EndpointInput.r, EndpointInput.windowCount,
    EndpointInput.winStart, EndpointInput.winEnd, EndpointInput.f, EndpointInput.L]

/-- Exact weight map of the actual first donor, before any compressed kernel ranks. -/
theorem literal_donor91win0_x_zero1741
    (u : TensorIndex 13 13 91 → ZMod 1009)
    (h : ((tangentMatrix raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ)ᵀ).mulVec u = 0)
    (i : Fin 13) :
    (∑ j : Fin 13, ∑ k : Fin 91,
      (raw91seed1.coordY donor91win0 j *
        (if k.val < 3 then (raw91seed1.bandWeight 0 k.val : ZMod 1009) else 0)) * u (i,j,k)) = 0 := by
  have hrow := congrFun h (donor91win0,.inl i)
  rw [literal_first_arm raw91seed1.coordX raw91seed1.coordY raw91seed1.coordZ
    u donor91win0 i] at hrow
  simp only [Pi.zero_apply] at hrow
  refine Eq.trans ?_ hrow
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun z : ZMod 1009 => (raw91seed1.coordY donor91win0 j * z) * u (i,j,k))
    (literal_donor91win0_coord1741 k).symm

#print axioms input91seed1_shape1741
#print axioms literal_pair91seed1_zero1741
#print axioms literal_initial91seed1_zero1741
#print axioms literal_donor91win0_coord1741
#print axioms literal_donor91win0_x_zero1741
end RectangularH3.LowDeficit.BAND
