import BandWindow0CarryExact
import BandWindow0Incoming

namespace RectangularH3.LowDeficit.BAND
open Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem win0_incoming_slice2
    (d : Fin 3 → Fin 10 → ZMod 1009) (i : Fin 10) :
    win0Incoming d (win0Slice2Pos i) = d 2 i := by
  have hq : (20+i.val)/10 = 2 := by have := i.isLt; omega
  have hr : (20+i.val)%10 = i.val := by have := i.isLt; omega
  change d (⟨(20+i.val)/10, _⟩ : Fin 3) (⟨(20+i.val)%10, _⟩ : Fin 10) = _
  exact congrArg₂ d (Fin.ext hq) (Fin.ext hr)

/-- Exact free coordinates for the actual first-window homogeneous input.
The surviving slice is transported through the archived basis, not through
an arbitrary subspace of the right dimension. -/
theorem win0_incoming_carry_unique
    (hA : win0Physical win0K = win0A) (hN : win0A*win0N=0)
    (hL : (win0L*win0A).submatrix id (fun p => win0Split (.inl p))=1)
    (d : Fin 3 → Fin 10 → ZMod 1009)
    (hv : (win0Physical win0K).mulVec (win0Incoming d)=0) :
    ∃! f : Fin 6 → ZMod 1009,
      win0N.mulVec f=win0Incoming d ∧ win0CarryReadout.mulVec f=(win0K 2).mulVec (d 2) := by
  let f : Fin 6 → ZMod 1009 := fun j => win0Incoming d (win0Split (.inr j))
  have hf : win0N.mulVec f=win0Incoming d :=
    win0_physical_exact_of_receipts win0K hA hN hL _ hv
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

#print axioms win0_incoming_carry_unique
end RectangularH3.LowDeficit.BAND
