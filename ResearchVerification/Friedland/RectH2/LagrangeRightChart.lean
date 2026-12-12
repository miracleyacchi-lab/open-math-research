import ResearchVerification.Friedland.RectH2.DiagonalDetector
import ResearchVerification.Friedland.RectH2.RightStackedRank
import Mathlib.Algebra.MvPolynomial.Rename

/-! RECT-H2, 206ad431 §3.2. Construct the original disjoint-support
right inverse chart using actual coefficients of Lagrange polynomials.
The same node tuple works for every group, and no arbitrary entries
of the projected inverse are introduced. -/
namespace ResearchVerification.Friedland.RectH2.LagrangeRightChart

open Matrix WeightedMoments DiagonalDetector
open scoped BigOperators

/-- Evaluation of a polynomial whose degree fits exactly in the
finite coefficient array. -/
theorem eval_fin (m : ℕ) (p : Polynomial ℂ)
    (hd : p.natDegree+1=m) (z : ℂ) :
    (∑ k : Fin m, p.coeff k.val*z^k.val)=p.eval z := by
  rw [Polynomial.eval_eq_sum_range,hd,Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Finset.mem_range.mp hk]

theorem local_basis_eval (t : ℕ) (x : Node t → ℂ)
    (hx : Function.Injective x) (i j : Node t) :
    (∑ k : Node t, (Lagrange.basis Finset.univ x j).coeff k.val * (x i)^k.val) =
      if i=j then 1 else 0 := by
  have hd : (Lagrange.basis Finset.univ x j).natDegree=3*t := by
    have H := Lagrange.natDegree_basis hx.injOn (Finset.mem_univ j)
    simpa using H
  rw [eval_fin (3*t+1) _ (by omega) (x i)]
  by_cases hij : i=j
  · subst i
    rw [if_pos rfl,Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)]
  · rw [if_neg hij,Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]

section Chart
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev Nodes (t : H → ℕ) := Index t 0

def groupNodes (t : H → ℕ) (x : Nodes t → ℂ) (h : H) :
    Node (t h) → ℂ := fun i => x ⟨h,i⟩

/-- The actual weighted inverse has the Lagrange coefficients multiplied
by the node, because the original evaluation columns start at exponent -1. -/
noncomputable def inverseChart (t : H → ℕ) (x : Nodes t → ℂ) :
    Matrix (Index t 0) (Nodes t) ℂ :=
  fun j n => if j.1=n.1 then
    x n * (Lagrange.basis Finset.univ (groupNodes t x n.1) n.2).coeff j.2.val
    else 0

noncomputable def chart (t : H → ℕ) (x : Nodes t → ℂ) :
    Matrix (Nodes t) (Index t 0) ℂ :=
  evaluation t 0 x (EvaluationChart.supportWeights t 0 (Equiv.refl _))

/-- The proposed inverse is a right inverse of the literal weighted
Vandermonde chart, by disjoint support and polynomial interpolation. -/
theorem chart_right_inverse (t : H → ℕ) (x : Nodes t → ℂ)
    (hnz : ∀ n,x n≠0)
    (hinj : ∀ h,Function.Injective (groupNodes t x h)) :
    chart t x * inverseChart t x=1 := by
  classical
  ext a b
  rcases a with ⟨g,i⟩
  rcases b with ⟨h,j⟩
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  rw [Finset.sum_eq_single g]
  · by_cases he : g=h
    · subst h
      have hterm (k : Node (t g)) :
          chart t x ⟨g,i⟩ ⟨g,k⟩ * inverseChart t x ⟨g,k⟩ ⟨g,j⟩ =
          ((x ⟨g,i⟩)⁻¹*x ⟨g,j⟩) *
            ((Lagrange.basis Finset.univ (groupNodes t x g) j).coeff k.val *
              (x ⟨g,i⟩)^k.val) := by
        change (if g=g then (1:ℂ) else 0)*(x ⟨g,i⟩)⁻¹*(x ⟨g,i⟩)^k.val *
          (if g=g then x ⟨g,j⟩ *
            (Lagrange.basis Finset.univ (groupNodes t x g) j).coeff k.val else 0)=_
        simp only [if_pos rfl,one_mul]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      change ((x ⟨g,i⟩)⁻¹*x ⟨g,j⟩) *
        (∑ k : Node (t g), (Lagrange.basis Finset.univ
          (groupNodes t x g) j).coeff k.val * (groupNodes t x g i)^k.val) = _
      rw [local_basis_eval (t g) (groupNodes t x g) (hinj g)]
      by_cases hij : i=j
      · subst j
        simp [Matrix.one_apply,hnz]
      · have hne : (⟨g,i⟩ : Nodes t) ≠ ⟨g,j⟩ := by
          intro H
          apply hij
          exact Fin.ext (congrArg (fun a : Nodes t => a.2.val) H)
        simp [Matrix.one_apply,hij,hne]
    · have hterm (k : Node (t g)) :
          inverseChart t x ⟨g,k⟩ ⟨h,j⟩=0 := by
        change (if g=h then x ⟨h,j⟩ *
          (Lagrange.basis Finset.univ (groupNodes t x h) j).coeff k.val else 0)=0
        rw [if_neg he]
      have hne : (⟨g,i⟩ : Nodes t) ≠ ⟨h,j⟩ :=
        fun H => he (congrArg Sigma.fst H)
      simp [hterm,Matrix.one_apply,hne]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro a _
    have hz : chart t x ⟨g,i⟩ ⟨k,a⟩=0 := by
      change (if g=k then (1:ℂ) else 0)*(x ⟨g,i⟩)⁻¹*(x ⟨g,i⟩)^a.val=0
      rw [if_neg (Ne.symm hk),zero_mul,zero_mul]
    rw [hz,zero_mul]
  · simp

theorem chart_left_inverse (t : H → ℕ) (x : Nodes t → ℂ)
    (hnz : ∀ n,x n≠0)
    (hinj : ∀ h,Function.Injective (groupNodes t x h)) :
    inverseChart t x * chart t x=1 :=
  Matrix.mul_eq_one_comm.mp (chart_right_inverse t x hnz hinj)

/-- The inverse row of exponent 3j-1 is exactly the coefficient
of shifted exponent 3j in the Lagrange polynomial. -/
theorem selected_lagrange (t : H → ℕ) (x : Nodes t → ℂ)
    (h : H) (i : Node (t h)) (j : Fin (t h+1)) :
    projection t 0 (inverseChart t x) ⟨h,j⟩ ⟨h,i⟩ =
      lagrangeRows (t h) (groupNodes t x h) i j := by
  change (if h=h then x ⟨h,i⟩ *
    (Lagrange.basis Finset.univ (groupNodes t x h) i).coeff (3*j.val) else 0)=_
  rw [if_pos rfl]
  rfl

theorem selected_off_group (t : H → ℕ) (x : Nodes t → ℂ)
    (h h' : H) (hne : h≠h') (j : Fin (t h'+1)) (i : Node (t h)) :
    projection t 0 (inverseChart t x) ⟨h',j⟩ ⟨h,i⟩=0 := by
  change (if h'=h then x ⟨h,i⟩ *
    (Lagrange.basis Finset.univ (groupNodes t x h) i).coeff (3*j.val) else 0)=0
  rw [if_neg (Ne.symm hne)]

/-- All groups use the same node space. The product of the renamed
actual detector polynomials and all distinct-cube factors is nonzero. -/
noncomputable def globalGood (t : H → ℕ) : MvPolynomial (Nodes t) ℂ :=
  (∏ h : H, MvPolynomial.rename (fun i : Node (t h) => (⟨h,i⟩ : Nodes t))
      (goodNodes (t h))) *
    (∏ n : Nodes t, MvPolynomial.X n *
      ∏ k ∈ Finset.univ.erase n, (MvPolynomial.X n^3-MvPolynomial.X k^3))

theorem globalGood_nonzero (t : H → ℕ) : globalGood t ≠ 0 := by
  classical
  unfold globalGood
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro h _
    have hinj : Function.Injective (fun i : Node (t h) => (⟨h,i⟩ : Nodes t)) := by
      intro i j hij
      exact Fin.ext (congrArg (fun a : Nodes t => a.2.val) hij)
    intro hz
    apply goodNodes_nonzero (t h)
    apply MvPolynomial.rename_injective _ hinj
    rwa [map_zero]
  · apply Finset.prod_ne_zero_iff.mpr
    intro n _
    apply mul_ne_zero
    · intro hz
      have H := congrArg (MvPolynomial.eval (fun k : Nodes t => if k=n then (1:ℂ) else 0)) hz
      simp at H
    · apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      have hne := (Finset.mem_erase.mp hk).1
      intro hz
      have H := congrArg (MvPolynomial.eval (fun a : Nodes t => if a=n then (1:ℂ) else 0)) hz
      simp [hne] at H

/-- Simultaneous nonvanishing across all groups, not merely separate
choices of nodes that may coincide between groups. -/
theorem exists_global_nodes (t : H → ℕ) :
    ∃ x : Nodes t → ℂ, (∀ n,x n≠0) ∧
      Function.Injective (fun n => (x n)^3) ∧
      ∀ h (i : Node (t h)),
        DiagonalEvaluation.detector (t h) (x ⟨h,i⟩)
          (lagrangeRows (t h) (groupNodes t x h) i)≠0 := by
  classical
  have hex : ∃ x : Nodes t → ℂ, MvPolynomial.eval x (globalGood t)≠0 := by
    by_contra! h
    apply globalGood_nonzero t
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  unfold globalGood at hx
  rw [map_mul] at hx
  have hgroups := (mul_ne_zero_iff.mp hx).1
  have hpairs := (mul_ne_zero_iff.mp hx).2
  rw [map_prod] at hgroups
  simp only [map_prod,map_mul,map_pow,map_sub,MvPolynomial.eval_X] at hpairs
  have hp (n : Nodes t) :
      x n * (∏ k ∈ Finset.univ.erase n, ((x n)^3-(x k)^3))≠0 :=
    (Finset.prod_ne_zero_iff.mp hpairs) n (Finset.mem_univ n)
  have hn (n : Nodes t) : x n≠0 := (mul_ne_zero_iff.mp (hp n)).1
  have hcube : Function.Injective (fun n => (x n)^3) := by
    intro n k he
    by_contra hne
    have hm : k ∈ Finset.univ.erase n := Finset.mem_erase.mpr
      ⟨Ne.symm hne,Finset.mem_univ k⟩
    exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (hp n)).2)
      k hm (sub_eq_zero.mpr he)
  refine ⟨x,hn,hcube,?_⟩
  intro h i
  have hg := (Finset.prod_ne_zero_iff.mp hgroups) h (Finset.mem_univ h)
  rw [MvPolynomial.eval_rename] at hg
  change MvPolynomial.eval (groupNodes t x h) (goodNodes (t h))≠0 at hg
  unfold goodNodes at hg
  simp only [map_prod,map_mul,map_pow,map_sub,MvPolynomial.eval_X] at hg
  have hi := (Finset.prod_ne_zero_iff.mp hg) i (Finset.mem_univ i)
  have hnum : numericNumerator (t h) (groupNodes t x h) i≠0 := by
    intro hz
    apply hi
    rw [evaluate_numerator,hz,zero_mul,zero_mul]
  have hlocal : Function.Injective (groupNodes t x h) := by
    intro a b hab
    have H : (⟨h,a⟩ : Nodes t)=⟨h,b⟩ :=
      hcube (congrArg (fun z : ℂ => z^3) hab)
    exact Fin.ext (congrArg (fun n : Nodes t => n.2.val) H)
  change DiagonalEvaluation.detector (t h) (groupNodes t x h i)
    (lagrangeRows (t h) (groupNodes t x h) i) ≠ 0
  rw [lagrange_detector]
  exact mul_ne_zero (mul_ne_zero (hn ⟨h,i⟩)
    (Lagrange.nodalWeight_ne_zero hlocal.injOn (Finset.mem_univ i))) hnum

/-- The genuine right chart detects the entire path kernel under
the original dimension-cap inequality. -/
theorem exists_actual_right_detector {G : Type} [Fintype G] [DecidableEq G]
    (s : G → ℕ) (t : H → ℕ)
    (hcap : ∀ (g : G) (h : H), s g-t h ≤ 3*t h+1) :
    ∃ x : Nodes t → ℂ, (∀ n,x n≠0) ∧ Function.Injective x ∧
      ∃ V : Matrix (Index t 0) (Nodes t) ℂ,
        V*chart t x=1 ∧
        ∀ X : Matrix (Input s) (Output t) ℂ,
          ActualPathBlocks.paired s t X=0 →
          DiagonalEvaluation.diagonalArray s t x (projection t 0 V) X=0 → X=0 := by
  obtain ⟨x,hn,hcube,hdet⟩ := exists_global_nodes t
  have hi : Function.Injective x := fun _ _ H => hcube (congrArg (fun z : ℂ => z^3) H)
  have hlocal (h : H) : Function.Injective (groupNodes t x h) := by
    intro a b hab
    exact Fin.ext (congrArg (fun n : Nodes t => n.2.val) (hi hab))
  refine ⟨x,hn,hi,inverseChart t x,chart_left_inverse t x hn hlocal,?_⟩
  intro X hX hE
  apply DiagonalEvaluation.actual_diagonal_injective s t x
    (projection t 0 (inverseChart t x)) X (selected_off_group t x) hcap _ _ hX hE
  · intro h a b hab
    exact Fin.ext (congrArg (fun n : Nodes t => n.2.val) (hcube hab))
  · intro h i
    have H : (fun j => projection t 0 (inverseChart t x) ⟨h,j⟩ ⟨h,i⟩) =
      lagrangeRows (t h) (groupNodes t x h) i := by
      funext j
      exact selected_lagrange t x h i j
    rw [H]
    exact hdet h i

end Chart

#print axioms local_basis_eval
#print axioms chart_left_inverse
#print axioms selected_lagrange
#print axioms selected_off_group
#print axioms globalGood_nonzero
#print axioms exists_global_nodes
#print axioms exists_actual_right_detector
end ResearchVerification.Friedland.RectH2.LagrangeRightChart
