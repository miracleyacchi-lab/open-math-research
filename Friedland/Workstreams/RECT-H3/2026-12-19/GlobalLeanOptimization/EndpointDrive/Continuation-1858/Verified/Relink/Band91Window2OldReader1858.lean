import Band91Window1Carry1858
import BandW2Reader41858Fast1858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91W1SelectLast1858 : Matrix (Fin 11) (Fin 7) (ZMod 1009) :=
  BandW1Norm1858Kernel.submatrix (fun f => band91W1Slot1858 (.inr (1,f))) id

theorem band91W1PostLast1858 :
    band91W1Post1858 4 = nArm41818 * band91W1SelectLast1858 := by
  ext i j
  let h (q : Fin 9 ⊕ (Fin 2 × Fin 11)) :=
    band91W1Read1858 4 i q * BandW1Norm1858Kernel (band91W1Slot1858 q) j
  have he : (∑ f : Fin 31,
      band91W1Read1858 4 i (band91W1Slot1858.symm f) * BandW1Norm1858Kernel f j) =
      ∑ q, h q := by
    have hc := band91W1Slot1858.symm.sum_comp h
    simpa only [h, Equiv.apply_symm_apply] using hc
  change ((band91W1Read1858 4).submatrix id band91W1Slot1858.symm * BandW1Norm1858Kernel) i j = _
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq]
  change (∑ f : Fin 31,
    band91W1Read1858 4 i (band91W1Slot1858.symm f) * BandW1Norm1858Kernel f j) = _
  rw [he,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [h,band91W1Read1858,Sum.elim_inl,Sum.elim_inr,Fin.val_zero,
    show (0 : Nat) ≠ 1 from by decide,if_false,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

def band91W2OldReader1858 : Matrix (Fin 35) (Fin 7) (ZMod 1009) :=
  fun i j => (BandW2Reader41858R i j : ZMod 1009)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W2OldReaderA1858 : ∀ (i : Fin 35) (j : Fin 11),
    (BandW2Reader41858A i j : ZMod 1009) = nArm41818 i j := by
  have h : ∀ (i : Fin 35) (j : Fin 11), ((BandW2Reader41858A i j : ZMod 1009)).val = (nArm41818 i j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem band91W2OldReaderB1858 : ∀ (i : Fin 11) (j : Fin 7),
    (BandW2Reader41858B i j : ZMod 1009) = band91W1SelectLast1858 i j := by
  have h : ∀ (i : Fin 11) (j : Fin 7), ((BandW2Reader41858B i j : ZMod 1009)).val = (band91W1SelectLast1858 i j).val := by
    decide +kernel
  intro i j
  exact ZMod.val_injective 1009 (h i j)

theorem band91W2OldReaderPhysical1858 :
    band91W2OldReader1858 = band91W1Post1858 4 := by
  rw [band91W1PostLast1858]
  ext i j
  have e := BandW2Reader41858Exact i j
  exact (show (band91W2OldReader1858 i j : ZMod 1009) = (BandW2Reader41858R i j : ZMod 1009) from rfl).trans
    ((by simpa only [band91W2OldReaderA1858,band91W2OldReaderB1858] using e.symm :
      (BandW2Reader41858R i j : ZMod 1009) = ∑ t : Fin 11, nArm41818 i t * band91W1SelectLast1858 t j).trans
      (Matrix.mul_apply (M:=nArm41818) (N:=band91W1SelectLast1858) (i:=i) (k:=j)).symm)

#print axioms band91W1PostLast1858
#print axioms band91W2OldReaderPhysical1858
end RectangularH3.LowDeficit.BAND
