import BandWindow0PhysicalReadback
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- The 11th and 12th physical first-axis arms see only the identity
tail of the already-verified pair basis. This does not inspect the
135 pivot rows. -/
def win0PairFreeArm (off : Fin 2) (j : Fin 13) : Fin 34 :=
  ⟨8+13*off.val+j.val, by have := off.isLt; have := j.isLt; omega⟩

private theorem win0_pair_free_arm_index (off : Fin 2) (j : Fin 13) :
    pairPilotFree (win0PairFreeArm off j) =
      ((⟨11+off.val, by have := off.isLt; omega⟩ : Fin 13),j) := by
  fin_cases off <;> fin_cases j <;> rfl

theorem band_pureC_tail_arm
    (X Y : Fin 13 → ZMod 1009) (off : Fin 2) (f : Fin 34) :
    win0CSmallForm X Y pairPilotN
      (⟨10+off.val, by have := off.isLt; omega⟩ : Fin 24) f =
      ∑ j : Fin 13, if win0PairFreeArm off j = f then Y j else 0 := by
  have hentry (j : Fin 13) :
      pairPilotN ((⟨11+off.val, by have := off.isLt; omega⟩ : Fin 13),j) f =
        if win0PairFreeArm off j = f then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin 34) (Fin 34) (ZMod 1009) =>
      M (win0PairFreeArm off j) f) pairPilotN_free
    simpa only [Matrix.submatrix_apply,id_eq,Matrix.one_apply,win0_pair_free_arm_index] using h
  have harm : win0ArmIndex (⟨10+off.val, by have := off.isLt; omega⟩ : Fin 24) =
      Sum.inl ⟨(⟨11+off.val, by have := off.isLt; omega⟩ : Fin 13),by simp⟩ := by
    fin_cases off <;> rfl
  rw [win0CSmallForm,harm]
  simp only [hentry,mul_ite,mul_one,mul_zero]

/-- Closed coefficient on the fixed free-coordinate interval. This replaces
a repeated 13-term computation for every archived C entry. -/
theorem band_pureC_tail_arm_interval
    (X Y : Fin 13 → ZMod 1009) (off : Fin 2) (f : Fin 34) :
    win0CSmallForm X Y pairPilotN
      (⟨10+off.val, by have := off.isLt; omega⟩ : Fin 24) f =
        if h : 8+13*off.val ≤ f.val ∧ f.val < 8+13*off.val+13 then
          Y ⟨f.val-(8+13*off.val), by omega⟩ else 0 := by
  rw [band_pureC_tail_arm]
  let t := 8+13*off.val
  change _ = if h : t ≤ f.val ∧ f.val < t+13 then
    Y ⟨f.val-t, by omega⟩ else 0
  split
  next h =>
    let j : Fin 13 := ⟨f.val-t, by omega⟩
    change _ = Y j
    have hcomp (i : Fin 13) : win0PairFreeArm off i = f ↔ i = j := by
      constructor
      · intro he
        have hv := congrArg Fin.val he
        change t+i.val=f.val at hv
        apply Fin.ext
        change i.val=f.val-t
        omega
      · rintro rfl
        apply Fin.ext
        change t+(f.val-t)=f.val
        omega
    simp only [hcomp,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  next h =>
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro he
    have hv := congrArg Fin.val he
    change t+i.val=f.val at hv
    have := i.isLt
    exact h ⟨by omega,by omega⟩

theorem win0_C_read_tail_arm
    (off : Fin 2) (f : Fin 34) :
    win0CRead (⟨10+off.val, by have := off.isLt; omega⟩ : Fin 24) f =
      win0CArchived (⟨10+off.val, by have := off.isLt; omega⟩ : Fin 24) f := by
  unfold win0CRead
  rw [band_pureC_tail_arm_interval]
  fin_cases off <;> fin_cases f <;> decide +kernel

theorem win0_CW_tail_arm_sparse
    (off : Fin 2) (j : Fin 30) :
    (win0CArchived * win0WSmall)
      (⟨10+off.val, by have := off.isLt; omega⟩ : Fin 24) j =
      ∑ k : Fin 13, win0YSmall k * win0WSmall (win0PairFreeArm off k) j := by
  rw [Matrix.mul_apply]
  simp_rw [← win0_C_read_tail_arm off, win0CRead, band_pureC_tail_arm, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  funext k
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

#print axioms band_pureC_tail_arm
#print axioms win0_C_read_tail_arm
#print axioms win0_CW_tail_arm_sparse
end RectangularH3.LowDeficit.BAND
