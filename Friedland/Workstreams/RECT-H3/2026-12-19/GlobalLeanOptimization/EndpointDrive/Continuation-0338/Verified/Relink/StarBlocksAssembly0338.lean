import ProjectedTangent

namespace RectangularH3.StarBlocks0338
open Matrix
open scoped BigOperators

variable {K : Type*} [Field K]
variable {R C D : Type*} [Fintype R] [Fintype C] [DecidableEq C] [Fintype D]

/-- Embed velocities on a selected set of columns by summing their delta vectors. -/
def insertVel (e : D → C) (v : D → K) : C → K :=
  fun c => ∑ d, if e d=c then v d else 0

omit [Fintype R] in
theorem mulVec_insertVel (A : Matrix R C K) (e : D → C) (v : D → K) (i : R) :
    A.mulVec (insertVel e v) i=∑ d, A i (e d)*v d := by
  classical
  simp only [Matrix.mulVec, dotProduct, insertVel, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_eq_single (e d)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

omit [Fintype R] [DecidableEq C] in
/-- A finite sequence of corrections, each vanishing on the earlier levels. -/
theorem surjective_of_level_corrections (A : Matrix R C K) (level : R → ℕ) (N : ℕ)
    (hb : ∀ i, level i<N)
    (hc : ∀ n : ℕ, ∀ T : R → K, ∃ q : C → K,
      (∀ i, level i=n → A.mulVec q i=T i) ∧
      ∀ i, level i<n → A.mulVec q i=0) :
    Function.Surjective A.mulVec := by
  intro T
  suffices H : ∀ n : ℕ, ∃ q : C → K, ∀ i, level i<n → A.mulVec q i=T i by
    obtain ⟨q,hq⟩ := H N
    exact ⟨q,funext fun i => hq i (hb i)⟩
  intro n
  induction n with
  | zero => exact ⟨0,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw,hz⟩ := hc n (fun i => T i-A.mulVec v i)
    refine ⟨v+w,fun i hi => ?_⟩
    rw [Matrix.mulVec_add,Pi.add_apply]
    by_cases he : level i=n
    · rw [hw i he]
      ring
    · rw [hz i (by omega),hv i (by omega),add_zero]

omit [Fintype R] in
/-- Rectangular block-diagonal surjectivity with only downward coupling.
There is no determinant of a growing size in this combinatorial assembly. -/
theorem surjective_of_block_columns
    {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix R C K) (tag : R → J) (level : J → ℕ) (N : ℕ)
    (hb : ∀ j, level j<N)
    (Cols : J → Type*) [∀ j, Fintype (Cols j)]
    (col : ∀ j, Cols j → C)
    (hdiag : ∀ j, Function.Surjective
      (A.submatrix (fun i : {i : R // tag i=j} => i.val) (col j)).mulVec)
    (hz : ∀ i j, tag i≠j → level (tag i)≤level j → ∀ c, A i (col j c)=0) :
    Function.Surjective A.mulVec := by
  classical
  apply surjective_of_level_corrections A (fun i => level (tag i)) N (fun i => hb (tag i))
  intro n T
  choose q hq using fun (j : J) => hdiag j (fun i => T i.val)
  let Vel : J → C → K := fun j => if level j=n then insertVel (col j) (q j) else 0
  refine ⟨∑ j, Vel j, ?_, ?_⟩
  · intro i hi
    rw [← Matrix.mulVecLin_apply, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single (tag i)]
    · simp only [Vel,hi,if_pos,Matrix.mulVecLin_apply]
      rw [mulVec_insertVel]
      exact congrFun (hq (tag i)) ⟨i,rfl⟩
    · intro j _ hneq
      by_cases hj : level j=n
      · simp only [Vel,hj,if_pos,Matrix.mulVecLin_apply,mulVec_insertVel]
        apply Finset.sum_eq_zero
        intro c _
        rw [hz i j (Ne.symm hneq) (by omega),zero_mul]
      · simp [Vel,hj]
    · simp
  · intro i hi
    rw [← Matrix.mulVecLin_apply, map_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : level j=n
    · simp only [Vel,hj,if_pos,Matrix.mulVecLin_apply,mulVec_insertVel]
      apply Finset.sum_eq_zero
      intro c _
      rw [hz i j (fun h=>by rw [h] at hi;omega) (by omega),zero_mul]
    · simp [Vel,hj]

#print axioms mulVec_insertVel
#print axioms surjective_of_level_corrections
#print axioms surjective_of_block_columns
end RectangularH3.StarBlocks0338
