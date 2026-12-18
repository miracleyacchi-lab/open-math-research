import SmallWideCoreOrderedMatrix151

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module
open scoped BigOperators
noncomputable section

/-- J lifts one local kernel coordinate. Tensor it with the identity on
the target quotient, exactly matching the published reduced table. -/
def liftKernelColumns151 {K : Type*} [Zero K] {R s Q : ℕ} (J : Matrix (Fin R) (Fin s) K) :
    Matrix (Fin R × Fin Q) (Fin s × Fin Q) K :=
  fun l d => if l.2 = d.2 then J l.1 d.1 else 0

theorem liftKernelColumns_mulVec151 {R s Q : ℕ} (J : Matrix (Fin R) (Fin s) ℂ)
    (u : Fin s × Fin Q → ℂ) (l : Fin R) (d : Fin Q) :
    (liftKernelColumns151 J).mulVec u (l,d) = J.mulVec (fun j => u (j,d)) l := by
  simp only [Matrix.mulVec,dotProduct,liftKernelColumns151,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single d]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

variable {S : Type*} [DecidableEq S]
variable {n q R : S → ℕ} {p k s : ℕ}

/-- In dimensions where raw coefficient certificates are large, verify
only the coefficient kernel coordinates. This has precisely s*q_h
variables instead of r_g*q_h. -/
theorem ordered_zero_of_reduced_matrix151 (D : Blocks149 n q R p) (g h : S)
    (J : Matrix (Fin (R g)) (Fin s) ℂ)
    (hJ : ∀ v ∈ LinearMap.ker (unselectedRows149 (k := k) D g).mulVecLin,
      ∃ u, J.mulVec u = v)
    (hinj : Function.Injective
      (actualCoreOrderedMatrix151 (k := k) D g h * liftKernelColumns151 J).mulVec)
    (B : Fin (R g) → Fin (q h) → ℂ) (hb : OrderedCotangent149 D k g h B) :
    B = 0 := by
  have hm (d : Fin (q h)) :
      (fun l => B l d) ∈ LinearMap.ker (unselectedRows149 (k := k) D g).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext iu
    obtain ⟨i,u⟩ := iu
    exact hb.1 i.val i.property u d
  choose C hc using fun d => hJ _ (hm d)
  let u : Fin s × Fin (q h) → ℂ := fun a => C a.2 a.1
  have he : (liftKernelColumns151 J).mulVec u = (fun a => B a.1 a.2) := by
    funext a
    obtain ⟨l,d⟩ := a
    rw [liftKernelColumns_mulVec151]
    exact congrFun (hc d) l
  have hz := ordered_mem_raw_kernel151 D g h B hb
  rw [← he,Matrix.mulVec_mulVec] at hz
  have hu : u = 0 := hinj (hz.trans (Matrix.mulVec_zero _).symm)
  rw [hu,Matrix.mulVec_zero] at he
  funext l d
  exact (congrFun he (l,d)).symm

#print axioms ordered_zero_of_reduced_matrix151
end
end RectangularH3.FortyEight.SmallWide
