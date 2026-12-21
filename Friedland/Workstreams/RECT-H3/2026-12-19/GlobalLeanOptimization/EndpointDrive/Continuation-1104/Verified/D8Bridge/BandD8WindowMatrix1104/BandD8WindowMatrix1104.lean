import BandD8Physical1104

namespace RectangularH3.LowDeficit.BAND

open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev F := ZMod 1009
private abbrev d8 := case3aD8Input1104

/-- Exact row order of the archived 49 retained arms: first i=1,…,12,
then second k=1,…,37. No claim about the eliminated radial rows. -/
def case3aD8Retained1104 (t : Fin d8.r) :
    Matrix (Fin 49) (Fin 13 × Fin 38) F :=
  fun i q =>
    if i.val < 12 then
      if q.1.val = i.val+1 then d8.coordY t q.2 else 0
    else
      if q.2.val = i.val-11 then d8.coordX t q.1 else 0

theorem case3aD8Retained_apply1104 (t : Fin d8.r)
    (v : Fin 13 × Fin 38 → F) (i : Fin 49) :
    (case3aD8Retained1104 t).mulVec v i =
    if h : i.val < 12 then
      ∑ k : Fin 38, d8.coordY t k * v (⟨i.val+1, by omega⟩, k)
    else
      ∑ k : Fin 13, d8.coordX t k * v (k, ⟨i.val-11, by have := i.isLt; omega⟩) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  split
  · rename_i hi
    let p : Fin 13 := ⟨i.val+1,by omega⟩
    simp only [case3aD8Retained1104, if_pos hi, ite_mul, zero_mul]
    rw [Finset.sum_eq_single p]
    · simp [p]
    · intro x _ hx
      have he : x.val ≠ i.val+1 := fun he => hx (Fin.ext he)
      simp [he]
    · simp
  · rename_i hi
    let p : Fin 38 := ⟨i.val-11,by have := i.isLt; omega⟩
    apply Finset.sum_congr rfl
    intro k _
    simp only [case3aD8Retained1104, if_neg hi, ite_mul, zero_mul]
    rw [Finset.sum_eq_single p]
    · simp [p]
    · intro x _ hx
      have he : x.val ≠ i.val-11 := fun he => hx (Fin.ext he)
      simp [he]
    · simp

private abbrev mark (j : Fin 62) : Fin d8.r :=
  ⟨d8.c+j.val, by have := j.isLt; change 375+j.val < 437; omega⟩

def case3aD8Cap1104 (j : ℕ) : ℕ := min 375 ((j*49+7)/8)

/-- Closed gate before the certificate-dependent kernel tests. -/
theorem case3aD8Cap_ends1104 : case3aD8Cap1104 0 = 0 ∧ case3aD8Cap1104 62 = 375 := by
  decide +kernel

/-- C_j for a single pair-kernel table N. Rows are literal arm contractions. -/
noncomputable def case3aD8C1104 (N : Matrix (Fin 13 × Fin 38) (Fin 57) F)
    (t : Fin d8.r) : Matrix (Fin 49) (Fin 57) F :=
  case3aD8Retained1104 t * N

noncomputable def case3aD8Test1104 (N : Matrix (Fin 13 × Fin 38) (Fin 57) F)
    (j : ℕ) (v : Fin 375 → Fin 57 → F) : Fin 49 → F :=
  if hj : j < 62 then
    (case3aD8C1104 N (mark ⟨j,hj⟩)).mulVec fun k =>
      ∑ s : Fin 375, case3aD8WindowWeight1104 ⟨j,hj⟩ s * v s k
  else 0

theorem case3aD8Test_support1104 (N : Matrix (Fin 13 × Fin 38) (Fin 57) F)
    (j : ℕ) (r s : Fin 375 → Fin 57 → F)
    (h : ∀ i : Fin 375, i.val < case3aD8Cap1104 (j+1) → r i = s i) :
    case3aD8Test1104 N j r = case3aD8Test1104 N j s := by
  unfold case3aD8Test1104
  split
  · rename_i hj
    apply congrArg ((case3aD8C1104 N (mark ⟨j,hj⟩)).mulVec)
    funext k
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < case3aD8Cap1104 (j+1)
    · rw [h i hi]
    · have hw : case3aD8WindowWeight1104 ⟨j,hj⟩ i = 0 := by
        unfold case3aD8WindowWeight1104
        exact if_neg (fun hh => hi hh.2)
      rw [hw, zero_mul, zero_mul]
  · rfl

/-- If the single actual pair chart N represents all stress slices, the
literal C_j window family annihilates those same coordinates. -/
theorem case3aD8Test_of_conormal1104
    (N : Matrix (Fin 13 × Fin 38) (Fin 57) F)
    (u : TensorIndex d8.a d8.b d8.c → F)
    (h : ((tangentMatrix d8.coordX d8.coordY d8.coordZ)ᵀ).mulVec u = 0)
    (v : Fin 375 → Fin 57 → F)
    (read : ∀ s : Fin 375, N.mulVec (v s) = fun q => u (q.1,q.2,s))
    (j : ℕ) (hj : j < 62) : case3aD8Test1104 N j v = 0 := by
  classical
  let g : Fin 62 := ⟨j,hj⟩
  let w (s : Fin 375) := case3aD8WindowWeight1104 g s
  have huw (q : Fin 13 × Fin 38) :
      N.mulVec (fun k => ∑ s : Fin 375, w s * v s k) q =
        ∑ s : Fin 375, w s * u (q.1,q.2,s) := by
    have hr (s : Fin 375) : u (q.1,q.2,s) = ∑ k : Fin 57, N q k * v s k :=
      (congrFun (read s) q).symm
    simp only [Matrix.mulVec, dotProduct, hr, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hwg : N.mulVec (fun k => ∑ s : Fin 375, w s * v s k) =
      fun q => ∑ s : Fin 375, w s * u (q.1,q.2,s) := funext huw
  rw [case3aD8Test1104, dif_pos hj, case3aD8C1104, ← Matrix.mulVec_mulVec]
  change (case3aD8Retained1104 (mark g)).mulVec
    (N.mulVec (fun k => ∑ s : Fin 375, w s * v s k)) = 0
  rw [hwg]
  obtain ⟨ha,hb⟩ := case3aD8Window_equations1104 u h g
  funext i
  rw [case3aD8Retained_apply1104, Pi.zero_apply]
  split
  · rename_i hi
    let i₀ : Fin 13 := ⟨i.val+1,by omega⟩
    change (∑ k : Fin 38, d8.coordY (mark g) k *
       ∑ s : Fin 375, w s * u (i₀,k,s)) = 0
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    convert ha i₀ using 1
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · rename_i hi
    let k₀ : Fin 38 := ⟨i.val-11,by have := i.isLt; omega⟩
    change (∑ k : Fin 13, d8.coordX (mark g) k *
       ∑ s : Fin 375, w s * u (k,k₀,s)) = 0
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    convert hb k₀ using 1
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring

#print axioms case3aD8Retained_apply1104
#print axioms case3aD8Test_support1104
#print axioms case3aD8Test_of_conormal1104
end RectangularH3.LowDeficit.BAND
