import BandWindow0PhysicalCarry
import BandWindow0KernelByInjectivity0848

namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Exact free coordinates for the actual first-window homogeneous input.
The surviving slice is transported through the archived basis, not through
an arbitrary subspace of the right dimension. -/
theorem win0_incoming_carry_unique_0848
    (hA : win0Physical win0K = win0A)
    (d : Fin 3 → Fin 10 → ZMod 1009)
    (hv : (win0Physical win0K).mulVec (win0Incoming d)=0) :
    ∃! f : Fin 6 → ZMod 1009,
      win0N.mulVec f=win0Incoming d ∧ win0CarryReadout.mulVec f=(win0K 2).mulVec (d 2) := by
  let f : Fin 6 → ZMod 1009 := fun j => win0Incoming d (win0Split (.inr j))
  have hf : win0N.mulVec f=win0Incoming d :=
    win0_kernel_injective_0848 _ (by simpa only [hA] using hv)
  refine ⟨f,⟨hf,?_⟩,fun g hg => ?_⟩
  · rw [win0_carry_readout_exact, hf]
    exact congrArg (fun x : Fin 10 → ZMod 1009 => (win0K 2).mulVec x)
      (funext (win0_incoming_slice2 d))
  · let A := win0N.submatrix (fun j => win0Split (.inr j)) id
    have hfree : A.mulVec g = g := by
      change (win0N.submatrix (fun j => win0Split (.inr j)) id).mulVec g = g
      rw [win0_free_literal,Matrix.one_mulVec]
    funext j
    calc
      g j = A.mulVec g j := (congrFun hfree j).symm
      _ = win0N.mulVec g (win0Split (.inr j)) := rfl
      _ = f j := congrFun hg.1 _

#print axioms win0_incoming_carry_unique_0848
end RectangularH3.LowDeficit.BAND
