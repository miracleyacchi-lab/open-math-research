import Band91Window1CActual1858
import BandW1Kernel1858
import Band91Arm3NativeKernel1818
import Band91Arm4NativeKernel1818
import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def band91W1Read1858 (_i : Fin 91) :
    Matrix (Fin 35) (Fin 9 ⊕ (Fin 2 × Fin 11)) (ZMod 1009) :=
  fun u j => j.elim (fun _ => 0) (fun q => if q.1.val=1 then nArm41818 u q.2 else 0)

def band91W1Post1858 (i : Fin 91) : Matrix (Fin 35) (Fin 7) (ZMod 1009) :=
  (band91W1Read1858 i).submatrix id band91W1Slot1858.symm * BandW1Norm1858Kernel

attribute [local irreducible] nArm31818 nArm41818 BandW1Norm1858Kernel

private theorem band91W1ZSum1858 (z : Band91Coeff1858) (i : Fin 35) :
    (∑ k : Fin 91, raw91seed1.coordZ bandW1Donor1858Label k * z k i) =
      330 * z 2 i + (333 * z 3 i + 117 * z 4 i) := by
  let labels : Finset (Fin 91) := {2,3,4}
  have hsum : (∑ k ∈ labels, raw91seed1.coordZ bandW1Donor1858Label k * z k i) =
      ∑ k : Fin 91, raw91seed1.coordZ bandW1Donor1858Label k * z k i := by
    apply Finset.sum_subset (Finset.subset_univ labels)
    intro k _ hk
    have hne (a : Fin 91) (ha : a ∈ labels) : k ≠ a := fun e => hk (e.symm ▸ ha)
    have h2 : k.val ≠ 2 := fun e => hne 2 (by decide) (Fin.ext e)
    have h3 : k.val ≠ 3 := fun e => hne 3 (by decide) (Fin.ext e)
    have h4 : k.val ≠ 4 := fun e => hne 4 (by decide) (Fin.ext e)
    rw [band91W1Support1858 k h2 h3 h4,zero_mul]
  rw [← hsum]
  have h2 : (2 : Fin 91) ∉ ({3,4} : Finset (Fin 91)) := by decide
  have h3 : (3 : Fin 91) ∉ ({4} : Finset (Fin 91)) := by decide
  change (∑ k ∈ ({2,3,4} : Finset (Fin 91)), _) = _
  rw [Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_singleton,
    band91W1Weights1858.1,band91W1Weights1858.2.1,band91W1Weights1858.2.2]

private theorem band91W1ReadFour1858 (u : Fin 9 → ZMod 1009)
    (v : Fin 2 → Fin 11 → ZMod 1009) :
    (band91W1Read1858 4).mulVec (bandJoin1818 u v) = nArm41818.mulVec (v 1) := by
  funext i
  change (∑ j : Fin 9 ⊕ (Fin 2 × Fin 11),
     band91W1Read1858 4 i j * bandJoin1818 u v j) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [band91W1Read1858,bandJoin1818,Sum.elim_inl,Sum.elim_inr,Fin.val_zero,
    show (0 : Nat) ≠ 1 from by decide,if_false,zero_mul,Finset.sum_const_zero,zero_add]
  rfl

theorem band91_window1_actual_carry1858
    (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
    (hold : bandCarry1818 z 2 3 window0PostReader1818) :
    bandCarry1818 z 4 5 band91W1Post1858 := by
  obtain ⟨u,hu,huz⟩ := hold
  have hz2 : window1OldReader21858.mulVec u = z 2 := by
    rw [window1OldReaderPhysical21858]
    exact hu 2 (by decide) (by decide)
  let v : Fin 2 → Fin 11 → ZMod 1009 := fun j f =>
    (z (band91W1Pick1858 j)) (arm0Index1818 (.inr f))
  have hz3 : nArm31818.mulVec (v 0) = z 3 :=
    arm3_kernel_reconstruct1818 (z 3) (hz.1 3)
  have hz4 : nArm41818.mulVec (v 1) = z 4 :=
    arm4_kernel_reconstruct1818 (z 4) (hz.1 4)
  have hV : band91W1V1858.mulVec (bandJoin1818 u v ∘ band91W1Slot1858.symm) =
      fun i => ∑ k : Fin 91, raw91seed1.coordZ bandW1Donor1858Label k * z k i := by
    funext i
    have e : (band91W1V1858.mulVec (bandJoin1818 u v ∘ band91W1Slot1858.symm)) i =
        (band91V1858 window1OldReader21858 band91W1Fresh1858 330 band91W1Weight1858).mulVec
          (bandJoin1818 u v) i :=
      band91W1Slot1858.symm.sum_comp
        (fun j => band91V1858 window1OldReader21858 band91W1Fresh1858 330 band91W1Weight1858 i j *
          bandJoin1818 u v j)
    rw [e,band91V_mulVec1858,hz2,Fin.sum_univ_two,band91W1ZSum1858]
    change 330 * z 2 i + (333 * (nArm31818.mulVec (v 0)) i + 117 * (nArm41818.mulVec (v 1)) i) = _
    rw [hz3,hz4]
  have hC : BandW1Norm1858C.mulVec (bandJoin1818 u v ∘ band91W1Slot1858.symm) = 0 := by
    rw [← band91W1CPhysical1858,← Matrix.mulVec_mulVec,hV]
    exact hz.2 1
  refine band91_single_old_carry1858 z 3 5 4 u v band91W1Fresh1858 band91W1Read1858
    BandW1Norm1858C BandW1Norm1858Kernel band91W1Slot1858
    (fun f => BandW1Norm1858Ix (.inr f)) BandW1Kernel1858Reconstruct huz ?_ ?_ hC
  · intro i hlo hhi
    by_cases he : i.val = 3
    · have hi : i = 3 := Fin.ext he
      subst i
      exact ⟨0,hz3⟩
    · have hi : i = 4 := Fin.ext (by omega)
      subst i
      exact ⟨1,hz4⟩
  · intro i hlo hhi
    have hi : i = 4 := Fin.ext (by omega)
    subst i
    exact band91W1ReadFour1858 u v |>.trans hz4

#print axioms band91_window1_actual_carry1858
end RectangularH3.LowDeficit.BAND
