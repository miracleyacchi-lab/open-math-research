import ResearchVerification.Friedland.RectH2.WeightedMoments
import ResearchVerification.Friedland.RectH2.FiniteDeformation

/-! RECT-H2 original proof 206ad431 §3.1: disjoint support
Vandermonde witness for the *actual* weighted evaluation chart.
The node tuple is arbitrary distinct and nonzero; thus the same
nodes can be used for both left and right charts. -/
namespace ResearchVerification.Friedland.RectH2.EvaluationChart

open Matrix WeightedMoments
open scoped BigOperators
variable {G N : Type} [Fintype G] [Fintype N] [DecidableEq G]

noncomputable def supportWeights (s : G → ℕ) (extra : ℕ)
    (e : N ≃ Index s extra) : N → G → ℂ :=
  fun n g => if (e n).1=g then 1 else 0

omit [Fintype N] in
/-- The original weighted matrix with disjoint group supports has
zero kernel by the ordinary Vandermonde theorem in each group. -/
theorem support_injective (s : G → ℕ) (extra : ℕ)
    (e : N ≃ Index s extra) (x : N → ℂ)
    (hx : Function.Injective x) (hnz : ∀ n, x n ≠ 0) :
    Function.Injective
      (evaluation s extra x (supportWeights s extra e)).mulVec := by
  classical
  apply FiniteDeformation.injective_of_zero
  intro v hv
  funext q
  rcases q with ⟨g,j⟩
  let node : Fin (3*s g+1+extra) → ℂ := fun a => x (e.symm ⟨g,a⟩)
  let coeff : Fin (3*s g+1+extra) → ℂ := fun b => v ⟨g,b⟩
  have hi : Function.Injective node := by
    intro a b hab
    have hh : (⟨g,a⟩ : Index s extra)=⟨g,b⟩ :=
      e.symm.injective (hx hab)
    exact Fin.ext (congrArg (fun u : Index s extra => u.2.val) hh)
  have he (a : Fin (3*s g+1+extra)) :
      (∑ b : Fin (3*s g+1+extra), node a ^ b.val * coeff b)=0 := by
    let n := e.symm (⟨g,a⟩ : Index s extra)
    have hn : (e n).1=g := by simp [n]
    have H := congrFun hv n
    change (∑ u : Index s extra,
      evaluation s extra x (supportWeights s extra e) n u * v u)=0 at H
    rw [Fintype.sum_sigma] at H
    have hsum :
        (∑ h : G, ∑ b : Fin (3*s h+1+extra),
          evaluation s extra x (supportWeights s extra e) n ⟨h,b⟩ * v ⟨h,b⟩) =
        ∑ b : Fin (3*s g+1+extra),
          evaluation s extra x (supportWeights s extra e) n ⟨g,b⟩ * v ⟨g,b⟩ := by
      apply Finset.sum_eq_single g
      · intro h _ hh
        simp [evaluation,supportWeights,hn,Ne.symm hh]
      · simp
    rw [hsum] at H
    have heval (b : Fin (3*s g+1+extra)) :
        evaluation s extra x (supportWeights s extra e) n ⟨g,b⟩ =
          (x n)⁻¹ * (x n)^b.val := by
      change (if (e n).1=g then (1:ℂ) else 0) * (x n)⁻¹ * (x n)^b.val = _
      rw [if_pos hn,one_mul]
    simp_rw [heval,mul_assoc] at H
    rw [← Finset.mul_sum] at H
    exact (mul_eq_zero.mp H).resolve_left (inv_ne_zero (hnz n))
  have hz : coeff=0 := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hi he
  exact congrFun hz j

/-- The same actual evaluation matrix has an inverse on the selected
row side, with no assumption of free projected coefficients. -/
theorem support_left_inverse (s : G → ℕ) (extra : ℕ)
    (e : N ≃ Index s extra) (x : N → ℂ)
    (hx : Function.Injective x) (hnz : ∀ n, x n ≠ 0) :
    ∃ V : Matrix (Index s extra) N ℂ,
      V * evaluation s extra x (supportWeights s extra e) = 1 := by
  classical
  let E := evaluation s extra x (supportWeights s extra e)
  have hs : Function.Surjective E.transpose.mulVec :=
    FiniteDeformation.transpose_surjective E (support_injective s extra e x hx hnz)
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  refine ⟨B.transpose,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
    using congrArg (fun A : Matrix (Index s extra) (Index s extra) ℂ => A.transpose) hB

/-- There is an actual disjoint-support chart with the prescribed
arbitrary distinct nonzero nodes, for either original exponent range. -/
theorem exists_chart (s : G → ℕ) (extra : ℕ)
    (e : N ≃ Index s extra) (x : N → ℂ)
    (hx : Function.Injective x) (hnz : ∀ n, x n ≠ 0) :
    ∃ alpha : N → G → ℂ, ∃ V : Matrix (Index s extra) N ℂ,
      V * evaluation s extra x alpha = 1 := by
  obtain ⟨V,hV⟩ := support_left_inverse s extra e x hx hnz
  exact ⟨supportWeights s extra e,V,hV⟩

#print axioms support_injective
#print axioms support_left_inverse
#print axioms exists_chart
end ResearchVerification.Friedland.RectH2.EvaluationChart
