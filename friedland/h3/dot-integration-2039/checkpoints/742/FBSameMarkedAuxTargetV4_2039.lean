import FBSameMarkedSlotSpanV5_2039

/- Exact structural basis coverage for the actual per-group target
   matrix. Each case follows from the literal deterministic slot data,
   never computes an ambient matrix rank. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {a n d:Nat}

theorem smAuxOwnColor_mem (L:SameMarkedLayout a n d) (g:Fin d) (i:Fin a):
    smCell i (L.color g)∈smAuxRange L g:=by
  have h:=smAuxOrdA_mem L g i
  have eq:smTensor (smAxis i) (smYgval L (smAuxEval L g) g)=smCell i (L.color g):=by
    funext ab
    change smAxis i ab.1*smYgval L (smAuxEval L g) g ab.2=
      smAxis i ab.1*smAxis (L.color g) ab.2
    rw [smAuxY_read,L.target_alpha]
    simp [smAxis]
  rwa [eq] at h

/-- The target H axes are already filled by actual ordinary B motions. -/
theorem smAuxH_mem (L:SameMarkedLayout a n d) (g:Fin d) (i:Fin a) (b:Fin 4)
    (hi:L.inH g i=true):smCell i b∈smAuxRange L g:=by
  have read:=L.target_read g i hi
  exact smAuxBSlot_mem L g (L.targetLabel g i) i b read.2 read.1

/-- Good axes use own-color donor subtraction; bad axes occur on BOTH
    actual donor alpha partitions, so their difference supplies f0. -/
theorem smAuxZero_mem (L:SameMarkedLayout a n d) (g:Fin d) (i:Fin a):
    smCell i 0∈smAuxRange L g:=by
  by_cases hi:L.inH g i=true
  · exact smAuxH_mem L g i 0 hi
  have hi0:L.inH g i=false:=Bool.eq_false_of_not_eq_true hi
  by_cases good:L.good g i=true
  · have r:=L.own_read g i hi0 good
    have h:=smAuxRadialSlot_combo L g (L.ownLabel g i) i r.2.2
    rw [r.1,r.2.1] at h
    simp only [if_true,one_smul] at h
    have v:= (smAuxRange L g).sub_mem h (smAuxOwnColor_mem L g i)
    simpa only [add_sub_cancel_left] using v
  · have good0:L.good g i=false:=Bool.eq_false_of_not_eq_true good
    have r0:=L.bad_zero_read g i hi0 good0
    have r1:=L.bad_one_read g i hi0 good0
    have z0:=smAuxRadialSlot_combo L g (L.badZeroLabel g i) i r0.2.2
    have z1:=smAuxRadialSlot_combo L g (L.badOneLabel g i) i r1.2.2
    rw [r0.1,r0.2.1] at z0
    rw [r1.1,r1.2.1] at z1
    simp only [if_neg (by decide : false ≠ true),zero_smul,add_zero] at z0
    simp only [if_true,one_smul] at z1
    have v:=(smAuxRange L g).sub_mem z1 z0
    simpa only [add_sub_cancel_left] using v

/-- Every literal Cartesian cell belongs to the genuine actual span. -/
theorem smAuxCell_mem (L:SameMarkedLayout a n d) (g:Fin d) (i:Fin a) (b:Fin 4):
    smCell i b∈smAuxRange L g:=by
  by_cases hi:L.inH g i=true
  · exact smAuxH_mem L g i b hi
  have hi0:L.inH g i=false:=Bool.eq_false_of_not_eq_true hi
  rcases L.colors_cover g b with h|h|h|h
  · rw [h]
    exact smAuxZero_mem L g i
  · rw [h]
    exact smAuxOwnColor_mem L g i
  · rw [h]
    by_cases good:L.good g i=true
    · have r:=L.donor_read g i hi0 good
      have z:=smAuxRadialSlot_combo L g (L.donorLabel g i) i r.2
      rw [r.1] at z
      -- Remove the actual marked-column vector if alpha is nonzero.
      by_cases al:L.alpha g (L.group (L.donorLabel g i))=true
      · rw [al] at z
        simp only [if_true,one_smul] at z
        have v:=(smAuxRange L g).sub_mem z (smAuxZero_mem L g i)
        simpa only [add_sub_cancel_right] using v
      · have al0:=Bool.eq_false_of_not_eq_true al
        rw [al0] at z
        simpa only [if_neg (by decide : false ≠ true),zero_smul,add_zero] using z
    · have good0:=Bool.eq_false_of_not_eq_true good
      have r:=L.bad_zero_read g i hi0 good0
      have z:=smAuxRadialSlot_combo L g (L.badZeroLabel g i) i r.2.2
      rw [r.1,r.2.1] at z
      simpa only [if_neg (by decide : false ≠ true),zero_smul,add_zero] using z
  · rw [h]
    have r:=L.third_read g i hi0
    have z:=smAuxRadialSlot_combo L g (L.thirdLabel g i) i r.2.2
    rw [r.1,r.2.1] at z
    simpa only [if_neg (by decide : false ≠ true),zero_smul,add_zero] using z

/-- Structural spanning of standard coordinate vectors gives actual
    surjectivity by an exact field-linear combination. No numeric rank. -/
theorem smAuxTarget_onto (L:SameMarkedLayout a n d) (g:Fin d):
    Function.Surjective (smAuxTarget L g).mulVec:=by
  classical
  intro T
  have hcell:∀ ab:Fin a×Fin 4,smCell ab.1 ab.2∈smAuxRange L g:=
    fun ab=>smAuxCell_mem L g ab.1 ab.2
  have lin:(∑ ab:Fin a×Fin 4,T ab•smCell ab.1 ab.2)∈smAuxRange L g:=by
    apply Submodule.sum_mem
    intro ab _
    exact (smAuxRange L g).smul_mem (T ab) (hcell ab)
  have eq:(∑ ab:Fin a×Fin 4,T ab•smCell ab.1 ab.2)=T:=by
    funext ab
    rw [Finset.sum_apply,Finset.sum_eq_single ab]
    · simp [smCell,smTensor,smAxis]
    · intro z _ ne
      have test:ab.1≠z.1∨ab.2≠z.2:=by
        by_contra! h
        exact ne (Prod.ext h.1.symm h.2.symm)
      rcases test with h|h
      · simp [smCell,smTensor,smAxis,h]
      · simp [smCell,smTensor,smAxis,h]
    · simp
  rw [eq] at lin
  exact lin

#print axioms smAuxOwnColor_mem
#print axioms smAuxH_mem
#print axioms smAuxZero_mem
#print axioms smAuxCell_mem
#print axioms smAuxTarget_onto
end
end RectangularH3.FBOriginalV24
