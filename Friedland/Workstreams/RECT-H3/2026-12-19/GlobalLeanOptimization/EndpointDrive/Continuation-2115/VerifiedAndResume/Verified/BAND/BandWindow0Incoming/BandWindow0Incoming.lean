import BandWindow0PhysicalReadback

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def win0SliceOf (j : Fin 30) : Fin 3 :=
  ⟨j.val/10,by have := j.isLt; omega⟩
private def win0SlotOf (j : Fin 30) : Fin 10 :=
  ⟨j.val%10,Nat.mod_lt _ (by decide)⟩

def win0Incoming (d : Fin 3 → Fin 10 → ZMod 1009) : Fin 30 → ZMod 1009 :=
  fun j => d (win0SliceOf j) (win0SlotOf j)

private theorem win0_slice_index (p : Fin 3 × Fin 10) :
    win0SliceOf (finProdFinEquiv p)=p.1 := by
  apply Fin.ext
  change (p.2.val+10*p.1.val)/10=p.1.val
  have h := p.2.isLt
  omega

private theorem win0_slot_index (p : Fin 3 × Fin 10) :
    win0SlotOf (finProdFinEquiv p)=p.2 := by
  apply Fin.ext
  change (p.2.val+10*p.1.val)%10=p.2.val
  have h := p.2.isLt
  omega

/-- First-window weights act on exactly the three fresh slice
coordinates of the original pair-kernel basis. -/
theorem win0_incoming_compressed_explicit (d : Fin 3 → Fin 10 → ZMod 1009)
    (i : Fin 34) :
    (win0WeightBlock win0K).mulVec (win0Incoming d) i =
      ∑ s : Fin 3, (pilot1395.bandWeight 0 s.val : ZMod 1009) *
        (win0K s).mulVec (d s) i := by
  rw [Matrix.mulVec_apply_eq_sum]
  rw [← (finProdFinEquiv : Fin 3 × Fin 10 ≃ Fin 30).sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have hs := win0_slice_index (s,f)
  have hf := win0_slot_index (s,f)
  change (pilot1395.bandWeight 0 (win0SliceOf (finProdFinEquiv (s,f))).val :
        ZMod 1009) * win0K (win0SliceOf (finProdFinEquiv (s,f))) i
        (win0SlotOf (finProdFinEquiv (s,f))) *
        d (win0SliceOf (finProdFinEquiv (s,f))) (win0SlotOf (finProdFinEquiv (s,f))) = _
  rw [hs,hf,mul_assoc]

theorem win0_incoming_physical_explicit (d : Fin 3 → Fin 10 → ZMod 1009)
    (p : Fin 13 × Fin 13) :
    (pairPilotN*win0WeightBlock win0K).mulVec (win0Incoming d) p =
      ∑ s : Fin 3, (pilot1395.bandWeight 0 s.val : ZMod 1009) *
        (pairPilotN*(win0K s)).mulVec (d s) p := by
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_apply_eq_sum]
  simp_rw [win0_incoming_compressed_explicit]
  simp_rw [← Matrix.mulVec_mulVec,Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  ring_nf

#print axioms win0_incoming_physical_explicit
end RectangularH3.LowDeficit.BAND
