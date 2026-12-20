import BandWindow0LiteralConormal
import BandWindow0PhysicalCarry

namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- At the fixed physical marks, the first-window conormal equations give a
unique live six-vector, whose readout is the original tensor's slice 2.
The three original slice coefficient identifications and the first window
matrix/PLU receipts are still explicit. -/
theorem win0_conormal_carry_from_receipts
    (hA : win0Physical win0K = win0A) (hN : win0A*win0N=0)
    (hL : (win0L*win0A).submatrix id (fun p => win0Split (.inl p))=1)
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (hu : ((tangentMatrix pilot1395.coordX pilot1395.coordY pilot1395.coordZ)ᵀ).mulVec u=0)
    (d : Fin 3 → Fin 10 → ZMod 1009)
    (hSlice : ∀ s : Fin 3, (pairPilotN * win0K s).mulVec (d s) =
      fun p => u (p.1,p.2,Fin.castLE (by decide : 3 ≤ 95) s)) :
    ∃! f : Fin 6 → ZMod 1009,
      win0N.mulVec f = win0Incoming d ∧
      pairPilotN.mulVec (win0CarryReadout.mulVec f) =
        fun p => u (p.1,p.2,Fin.castLE (by decide : 3 ≤ 95) (2 : Fin 3)) := by
  have hzero := win0_actual_residual_zero u hu d hSlice
  obtain ⟨f,hf,_⟩ := win0_incoming_carry_unique hA hN hL d hzero
  refine ⟨f,⟨hf.1,?_⟩,fun g hg => ?_⟩
  · rw [hf.2,Matrix.mulVec_mulVec]
    exact hSlice 2
  · have hfree : (win0N.submatrix (fun j => win0Split (.inr j)) id).mulVec g = g := by
      rw [win0_free_literal,Matrix.one_mulVec]
    have hfree' : (win0N.submatrix (fun j => win0Split (.inr j)) id).mulVec f = f := by
      rw [win0_free_literal,Matrix.one_mulVec]
    have he := hg.1.trans hf.1.symm
    funext j
    calc
      g j = win0N.mulVec g (win0Split (.inr j)) := (congrFun hfree j).symm
      _ = win0N.mulVec f (win0Split (.inr j)) := congrFun he _
      _ = f j := congrFun hfree' j

#print axioms win0_conormal_carry_from_receipts
end RectangularH3.LowDeficit.BAND
