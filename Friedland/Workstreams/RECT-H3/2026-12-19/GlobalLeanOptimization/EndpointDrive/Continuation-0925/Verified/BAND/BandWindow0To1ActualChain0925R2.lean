import BandWindow1WeightedPayload0925
import BandWindow0PhysicalCarry0848
import BandWindow0LiteralConormal
import BandLiteralWindowProduct

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 2600
set_option maxHeartbeats 2000000

private theorem band_win1_transport_generic_0925
    {a b c r : Nat} {i n m : Type}
    [Fintype n] [Fintype m]
    (x : Fin r → Fin a → ZMod 1009) (y : Fin r → Fin b → ZMod 1009)
    (z : Fin r → Fin c → ZMod 1009)
    (u : TensorIndex a b c → ZMod 1009)
    (hu : ((tangentMatrix x y z)ᵀ).mulVec u=0) (t : Fin r)
    (B : Matrix (Fin a × Fin b) n (ZMod 1009))
    (V : Matrix n m (ZMod 1009)) (v : m → ZMod 1009)
    (sel : i → ({k : Fin a // k.val ≠ 0} ⊕ {k : Fin b // k.val ≠ 0}))
    (hW : (B * V).mulVec v = fun p => ∑ k : Fin c, z t k * u (p.1,p.2,k)) :
    ((retainedArmRows (x t) (y t) * B * V).submatrix sel id).mulVec v = 0 := by
  funext j
  change ((retainedArmRows (x t) (y t) * B * V).mulVec v) (sel j) = (0 : ZMod 1009)
  rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec,hW]
  exact congrFun (retained_arm_of_actual_conormal x y z u hu t) (sel j)

theorem win1_actual_residual_zero_0925
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (hu : ((tangentMatrix pilot1395.coordX pilot1395.coordY pilot1395.coordZ)ᵀ).mulVec u = 0)
    (K3 K4 : Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (f : Fin 6 → ZMod 1009) (d3 d4 : Fin 10 → ZMod 1009)
    (h2 : pairPilotN.mulVec (win0CarryReadout.mulVec f) = fun p => u (p.1,p.2,2))
    (h3 : pairPilotN.mulVec (K3.mulVec d3) = fun p => u (p.1,p.2,3))
    (h4 : pairPilotN.mulVec (K4.mulVec d4) = fun p => u (p.1,p.2,4)) :
    (win1Physical0925 K3 K4).mulVec (Sum.elim f (Sum.elim d3 d4)) = 0 := by
  exact band_win1_transport_generic_0925 (a:=13) (b:=13) (c:=95) (r:=135)
    pilot1395.coordX pilot1395.coordY pilot1395.coordZ u hu 96
    pairPilotN (win1FirstLiveColumns K3 K4) (Sum.elim f (Sum.elim d3 d4)) win0ArmIndex
    (win1_actual_weighted_payload_0925 u K3 K4 f d3 d4 h2 h3 h4)

/-- Conditional only on the still-open physical/archived matrix identity and
the five initial slice receipts: the same carry is unique and usable in
the actual next window, without re-sampling or forgetting its old variables. -/
theorem win0_to_win1_physical_chain_0925
    (hA : win0Physical win0K = win0A)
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
  obtain ⟨f,hf,_⟩ := win0_incoming_carry_unique_0848 hA d hz
  have h2 : pairPilotN.mulVec (win0CarryReadout.mulVec f) = fun p => u (p.1,p.2,2) := by
    rw [hf.2,Matrix.mulVec_mulVec]
    exact h0 2
  refine ⟨f,⟨hf.1,h2,win1_actual_residual_zero_0925 u hu K3 K4 f d3 d4 h2 h3 h4⟩,?_⟩
  intro g hg
  have he := hg.1.trans hf.1.symm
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

#print axioms win1_actual_residual_zero_0925
#print axioms win0_to_win1_physical_chain_0925
end RectangularH3.LowDeficit.BAND
