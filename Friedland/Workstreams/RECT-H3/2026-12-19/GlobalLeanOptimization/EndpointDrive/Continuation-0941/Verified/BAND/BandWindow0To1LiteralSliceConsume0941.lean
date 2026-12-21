import BandLiteralSliceBinding0941
import BandWindow1LiteralSliceData0941
import BandWindow0To1ActualChain0925R2
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 2200
set_option maxHeartbeats 1500000

/-- Read the fresh window-1 slice kernels only from their literal A,L,K
records; a rank count alone does not supply this certificate. -/
theorem win1_fresh_slice_reconstruct_0941 (s : Fin 2)
    (hA : pilotLiteralSlicePhysical0941 (win1FreshSlice0941 s) = win1SliceA0941 s)
    (hN : win1SliceA0941 s * win1SliceK0941 s = 0)
    (hF : (win1SliceK0941 s).submatrix (fun j => win0SliceSplit (.inr j)) id = 1)
    (hL : (win1SliceL0941 s * win1SliceA0941 s).submatrix id
      (fun j => win0SliceSplit (.inl j)) = 1)
    (v : Fin 34 → ZMod 1009)
    (hv : (pilotLiteralSlicePhysical0941 (win1FreshSlice0941 s)).mulVec v = 0) :
    (win1SliceK0941 s).mulVec (fun j => v (win0SliceSplit (.inr j))) = v :=
  exact_of_free_and_pivot _ _ _ win0SliceSplit hN hF hL v (by simpa only [hA] using hv)

/-- The actual unique carry, with freshly entering coordinates derived from
the original front slices 3 and 4, not passed in as arbitrary d3,d4. -/
theorem win0_to_win1_from_literal_slice_kernels_0941
    (hA : win0Physical win0K=win0A)
    (u : TensorIndex 13 13 95 → ZMod 1009)
    (hu : ((tangentMatrix pilot1395.coordX pilot1395.coordY pilot1395.coordZ)ᵀ).mulVec u=0)
    (hPair : ∀ v : Fin 13 × Fin 13 → ZMod 1009,
      (pairMatrix pilot1395.coordX pilot1395.coordY).mulVec v=0 →
        pairPilotN.mulVec (v ∘ pairPilotFree)=v)
    (hK0 : ∀ s : Fin 3, ∀ v : Fin 34 → ZMod 1009,
      (pilotLiteralSlicePhysical0941 (Fin.castLE (by decide : 3≤95) s)).mulVec v=0 →
       (win0K s).mulVec (fun j => v (win0SliceSplit (.inr j)))=v)
    (hK1 : ∀ s : Fin 2, ∀ v : Fin 34 → ZMod 1009,
      (pilotLiteralSlicePhysical0941 (win1FreshSlice0941 s)).mulVec v=0 →
       (win1SliceK0941 s).mulVec (fun j => v (win0SliceSplit (.inr j)))=v) :
    ∃! f : Fin 6 → ZMod 1009,
      win0N.mulVec f = win0Incoming (fun s =>
        pilotLiteralSliceCoeffs0941 u (Fin.castLE (by decide : 3≤95) s)) ∧
      pairPilotN.mulVec (win0CarryReadout.mulVec f) = (fun p => u (p.1,p.2,2)) ∧
      (win1Physical0925 (win1SliceK0941 0) (win1SliceK0941 1)).mulVec
        (Sum.elim f (Sum.elim (pilotLiteralSliceCoeffs0941 u 3)
          (pilotLiteralSliceCoeffs0941 u 4))) = 0 := by
  let d : Fin 3 → Fin 10 → ZMod 1009 := fun s =>
    pilotLiteralSliceCoeffs0941 u (Fin.castLE (by decide : 3≤95) s)
  have h0 (s : Fin 3) : (pairPilotN * win0K s).mulVec (d s) =
      fun p => u (p.1,p.2,Fin.castLE (by decide : 3≤95) s) :=
    pilot_bind_literal_slice_0941 u hu hPair _ _ (hK0 s)
  have hn (s : Fin 2) : pairPilotN.mulVec ((win1SliceK0941 s).mulVec
      (pilotLiteralSliceCoeffs0941 u (win1FreshSlice0941 s))) =
        fun p => u (p.1,p.2,win1FreshSlice0941 s) := by
    rw [Matrix.mulVec_mulVec]
    exact pilot_bind_literal_slice_0941 u hu hPair _ _ (hK1 s)
  exact win0_to_win1_physical_chain_0925 hA u hu d h0 _ _ _ _ (hn 0) (hn 1)

#print axioms win1_fresh_slice_reconstruct_0941
#print axioms win0_to_win1_from_literal_slice_kernels_0941
end RectangularH3.LowDeficit.BAND
