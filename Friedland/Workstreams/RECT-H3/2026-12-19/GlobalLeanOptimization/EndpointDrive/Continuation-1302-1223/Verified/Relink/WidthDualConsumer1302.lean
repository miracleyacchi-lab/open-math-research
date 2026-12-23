import WidthShiftActual1302
import WidthQuotientActual1140
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace RectangularH3.WidthStep
open Matrix
open scoped BigOperators

/-- Exact image criterion for the actual own-arm columns, not just a
dimension count. This permits correcting a reduced-row kernel vector by
actual own-arm velocities before the first-order step. -/
theorem mem_image_of_dual_zero1302 {I J : Type*}
    [Fintype I] [Fintype J] (M : Matrix I J ℂ) (x : I→ℂ)
    (hx : ∀ q : I→ℂ, Mᵀ.mulVec q=0 → dotProduct q x=0) :
    ∃ w, M.mulVec w=x := by
  classical
  let W := LinearMap.range M.mulVecLin
  have hW : x∈W.dualAnnihilator.dualCoannihilator := by
    apply (Submodule.mem_dualCoannihilator x).mpr
    intro φ hφ
    let q (i : I) := φ (Pi.single i 1)
    have hEval (z : I→ℂ) : φ z=dotProduct q z := by
      have hz : z=∑ i,z i • (Pi.single i 1 : I→ℂ) := by
        funext j
        simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul]
      conv_lhs => rw [hz]
      rw [map_sum]
      simp [dotProduct,q,mul_comm]
    have hAnn : Mᵀ.mulVec q=0 := by
      funext j
      have hw : M.col j∈W := by
        refine ⟨Pi.single j 1,?_⟩
        exact Matrix.mulVec_single_one M j
      have hz := (Submodule.mem_dualAnnihilator φ).mp hφ (M.col j) hw
      rw [hEval] at hz
      simpa [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.col,mul_comm] using hz
    rw [hEval]
    exact hx q hAnn
  have hw : x∈W := by simpa only [Subspace.dualAnnihilator_dualCoannihilator_eq] using hW
  exact hw

theorem own_compensation_kernel1302 {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    (M : Matrix I J ℂ) (Own : Matrix J K ℂ) (z : J→ℂ)
    (h : ∀ q : I→ℂ, (M*Own)ᵀ.mulVec q=0 → dotProduct q (M.mulVec z)=0) :
    ∃ w, M.mulVec (z-Own.mulVec w)=0 := by
  obtain ⟨w,hw⟩ := mem_image_of_dual_zero1302 (M*Own) _ h
  exact ⟨w,by rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,hw,sub_self]⟩

/-- Own-arm columns are literally unchanged when an old first factor is
perturbed. Hence any correction by these actual columns stays fixed in
the first-order kernel-to-cokernel calculation. -/
theorem new_arm_shift_invariant1302 {E A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (s : A→ℂ) (v : FullRaw E A B C→ℂ) (d : E→A→ℂ) (t : ℂ)
    (u : NewTen A B C) (j : A) (arm : A⊕(Plus B⊕Plus C)) :
    quotientAt1302 s (shiftRaw1302 v d t) u (.inr j,arm)=
      quotientAt1302 s v u (.inr j,arm) := by
  have hFull (i : A) (b : Plus B) (c : Plus C) :
      ((fullTangent1140 s).map (MvPolynomial.eval (shiftRaw1302 v d t))) (i,b,c) (.inr j,arm)=
      ((fullTangent1140 s).map (MvPolynomial.eval v)) (i,b,c) (.inr j,arm) := by
    simp only [fullTangent1140,tangent_map1140]
    have hX : MvPolynomial.eval (shiftRaw1302 v d t) (rawX1140 (.inr j) i)=
        MvPolynomial.eval v (rawX1140 (.inr j) i) := by
      by_cases h : j=i <;> simp [rawX1140,h]
    rcases arm with p|p|p <;> simp [tangent1140,hX,eval_shift_y1302,eval_shift_z1302]
  exact hFull (newTenEmbed1140 u).1 (newTenEmbed1140 u).2.1 (newTenEmbed1140 u).2.2

/-- The actual own-velocity selection matrix, with original new-centre
labels. Its derivative contribution in the old-x direction is zero. -/
def ownVelocitySelector1302 {E A B C : Type*}
    [DecidableEq E] [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    Matrix (AllArms E A B C) (Arms A A (Plus B) (Plus C)) ℂ :=
  fun i j=>if i=(.inr j.1,j.2) then 1 else 0

theorem own_velocity_derivative_zero1302 {E A B C : Type*}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq E] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (s : A→ℂ) (v : FullRaw E A B C→ℂ) (d : E→A→ℂ) :
    (quotientAt1302 s (shiftRaw1302 v d 1)-quotientAt1302 s v) *
      (ownVelocitySelector1302 : Matrix (AllArms E A B C) (Arms A A (Plus B) (Plus C)) ℂ)=0 := by
  ext i j
  simp [Matrix.mul_apply,ownVelocitySelector1302,new_arm_shift_invariant1302]

/-- The real perturbation conclusion only needs the actual high kernel
columns to separate the residual conormals. The old-rank columns are
the identity, not a new rank hypothesis. -/
theorem grid_step_firstorder_dual1302 {a b c r : ℕ} {H : Type} [Fintype H]
    (old : GridSpan a b c r) (s : Fin a→ℂ)
    (v : FullRaw (Fin r) (Fin a) (Fin b) (Fin c)→ℂ) (d : Fin r→Fin a→ℂ)
    (V : Matrix (AllArms (Fin r) (Fin a) (Fin b) (Fin c)) H ℂ)
    (hK : quotientAt1302 s v*V=0)
    (hSep : ∀ q : NewTen (Fin a) (Fin b) (Fin c)→ℂ,
      (quotientAt1302 s v)ᵀ.mulVec q=0 →
      ((quotientAt1302 s (shiftRaw1302 v d 1)-quotientAt1302 s v)*V)ᵀ.mulVec q=0 → q=0) :
    GridSpan a (b+2) (c+2) (r+a) := by
  classical
  apply grid_step_of_firstorder1302 old s v d (1 : Matrix (AllArms (Fin r) (Fin a) (Fin b) (Fin c)) (AllArms (Fin r) (Fin a) (Fin b) (Fin c)) ℂ) V hK
  rw [Matrix.mul_one]
  apply surj_of_transpose_zero1140
  intro q hq
  apply hSep q
  · funext j
    have hh := congrFun hq (.inl j)
    exact hh
  · funext j
    have hh := congrFun hq (.inr j)
    exact hh

#print axioms mem_image_of_dual_zero1302
#print axioms own_compensation_kernel1302
#print axioms new_arm_shift_invariant1302
#print axioms own_velocity_derivative_zero1302
#print axioms grid_step_firstorder_dual1302
end RectangularH3.WidthStep
