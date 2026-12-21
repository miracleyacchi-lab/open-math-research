import BandWindow0To1ActualChain0925R2
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem win0_to_win1_of_actual_normalized_1248
    (hNorm : ∀ (p : Fin 24) (j : Fin 24 ⊕ Fin 6),
      (win0L * win0Physical win0K) p (win0Split j) =
        j.elim (fun q => (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) p q)
          (fun q => -win0N (win0Split (.inl p)) q))
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (hu : ((tangentMatrix pilot1395.coordX pilot1395.coordY pilot1395.coordZ)ᵀ).mulVec u = 0)
    (d : Fin 3 → Fin 10 → ZMod 1009)
    (h0 : ∀ s : Fin 3, (pairPilotN * win0K s).mulVec (d s) =
      fun p => u (p.1,p.2,Fin.castLE (by decide : 3 ≤ 95) s))
    (K3 K4 : Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (d3 d4 : Fin 10 → ZMod 1009)
    (h3 : pairPilotN.mulVec (K3.mulVec d3) = fun p => u (p.1,p.2,3))
    (h4 : pairPilotN.mulVec (K4.mulVec d4) = fun p => u (p.1,p.2,4)) :
    ∃! f : Fin 6 → ZMod 1009,
      win0N.mulVec f = win0Incoming d ∧
      pairPilotN.mulVec (win0CarryReadout.mulVec f) = (fun p => u (p.1,p.2,2)) ∧
      (win1Physical0925 K3 K4).mulVec (Sum.elim f (Sum.elim d3 d4)) = 0 := by
  have hz := win0_actual_residual_zero u hu d h0
  let f : Fin 6 → ZMod 1009 := fun j => win0Incoming d (win0Split (.inr j))
  have hrec : win0N.mulVec f = win0Incoming d :=
    kernel_reconstruct_of_normalized_table1200 (win0Physical win0K) win0N win0L
      win0Split win0_free_literal hNorm (win0Incoming d) hz
  have hcarry : win0CarryReadout.mulVec f = (win0K 2).mulVec (d 2) := by
    rw [win0_carry_readout_exact, hrec]
    exact congrArg (fun x : Fin 10 → ZMod 1009 => (win0K 2).mulVec x)
      (funext (win0_incoming_slice2 d))
  have h2 : pairPilotN.mulVec (win0CarryReadout.mulVec f) = fun p => u (p.1,p.2,2) := by
    rw [hcarry,Matrix.mulVec_mulVec]
    exact h0 2
  refine ⟨f,⟨hrec,h2,win1_actual_residual_zero_0925 u hu K3 K4 f d3 d4 h2 h3 h4⟩,?_⟩
  intro g hg
  have he := hg.1.trans hrec.symm
  have hfree (x : Fin 6 → ZMod 1009) :
      (win0N.submatrix (fun j => win0Split (.inr j)) id).mulVec x = x := by
    rw [win0_free_literal,Matrix.one_mulVec]
  funext j
  calc
    g j = (win0N.submatrix (fun j => win0Split (.inr j)) id).mulVec g j :=
      (congrFun (hfree g) j).symm
    _ = win0N.mulVec g (win0Split (.inr j)) := rfl
    _ = win0N.mulVec f (win0Split (.inr j)) := congrFun he _
    _ = f j := congrFun (hfree f) j

#print axioms win0_to_win1_of_actual_normalized_1248
end RectangularH3.LowDeficit.BAND
