import ResearchVerification.Friedland.RectH2.ActualPathBlocks
import ResearchVerification.Friedland.RectH2.ConormalElimination

/-! Original b2e8c890 §2 (and f1228468 §§1–3).
The rational pole is an actual normal direction. Its divided difference
is a negative separable product, and the genuine two-sided projection
is the literal product of the two pole moments. Free left projection
coefficients are handled by selection in the same evaluation inverse.
No claim of independent prescription or a completed geometric gate. -/
namespace ResearchVerification.Friedland.RectH2.RationalPoleProjection

open Matrix WeightedMoments LaurentProjection ActualPathBlocks
open scoped BigOperators

theorem pole_divided (x y lam : ℂ)
    (hx : x≠lam) (hy : y≠lam) (hxy : x≠y) :
    ((x-lam)⁻¹-(y-lam)⁻¹)/(x-y)= -((x-lam)⁻¹*(y-lam)⁻¹) := by
  field_simp [sub_ne_zero.mpr hx,sub_ne_zero.mpr hy,sub_ne_zero.mpr hxy] <;> ring

section Pole

variable {N O : Type}

noncomputable def poleWeight (x : N → ℂ) (y : O → ℂ)
    (lam : ℂ) (M : Matrix N O ℂ) : Matrix N O ℂ :=
  weight (fun n => (x n-lam)⁻¹) (fun o => (y o-lam)⁻¹) M

/-- Equality on every entry, including coincident shared nodes. The
shared diagonal is zero in the original conormal, not by convention. -/
theorem divided_pole_weight (x : N → ℂ) (y : O → ℂ)
    (lam : ℂ) (M : Matrix N O ℂ)
    (hx : ∀ n,x n≠lam) (hy : ∀ o,y o≠lam)
    (hdiag : ∀ n o,x n=y o → M n o=0) :
    (fun n o => (((x n-lam)⁻¹-(y o-lam)⁻¹)/(x n-y o))*M n o :
      Matrix N O ℂ) = -poleWeight x y lam M := by
  ext n o
  by_cases h : x n=y o
  · simp [poleWeight,weight,hdiag n o h]
  · rw [pole_divided _ _ _ (hx n) (hy o) h]
    simp only [poleWeight,weight,Matrix.neg_apply]
    ring

/-- Actual Laurent-plus-pole direction, with its necessary negative sign. -/
theorem divided_repair_weight (x : N → ℂ) (y : O → ℂ)
    (lam eta : ℂ) (M : Matrix N O ℂ)
    (hx : ∀ n,x n≠0) (hy : ∀ o,y o≠0)
    (hxl : ∀ n,x n≠lam) (hyl : ∀ o,y o≠lam)
    (hdiag : ∀ n o,x n=y o → M n o=0) :
    (fun n o => (((x n)^5-1/x n+eta*(x n-lam)⁻¹)-
      ((y o)^5-1/y o+eta*(y o-lam)⁻¹))/(x n-y o)*M n o :
      Matrix N O ℂ) =
      laurentWeight x y M-eta • poleWeight x y lam M := by
  have h0 := actual_weight x y M hx hy hdiag
  have h1 := divided_pole_weight x y lam M hxl hyl hdiag
  ext n o
  have e0 := congrArg (fun A : Matrix N O ℂ => A n o) h0
  have e1 := congrArg (fun A : Matrix N O ℂ => A n o) h1
  simp only [Matrix.neg_apply] at e1
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,← e0]
  have hp : (poleWeight x y lam M) n o =
      -(((x n-lam)⁻¹-(y o-lam)⁻¹)/(x n-y o)*M n o) := by
    simpa only [neg_neg] using (congrArg (fun z : ℂ => -z) e1).symm
  rw [hp]
  simp only [div_eq_mul_inv]
  ring

end Pole

section Projection
variable {I N O H U V : Type} [Fintype N] [Fintype O]
  [Fintype U] [Fintype V] [DecidableEq N] [DecidableEq O]

/-- Both factors are actual weighted moments of the original arrays. -/
theorem project_pole (P : Matrix I N ℂ) (A : Matrix N U ℂ)
    (X : Matrix U V ℂ) (B : Matrix V O ℂ) (Q : Matrix O H ℂ)
    (x : N → ℂ) (y : O → ℂ) (lam : ℂ) :
    P*poleWeight x y lam (A*X*B)*Q =
      (P*diagonal (fun n => (x n-lam)⁻¹)*A)*X*
      (B*diagonal (fun o => (y o-lam)⁻¹)*Q) := by
  exact project_weight P A X B Q _ _

theorem project_repair (P : Matrix I N ℂ) (A : Matrix N U ℂ)
    (X : Matrix U V ℂ) (B : Matrix V O ℂ) (Q : Matrix O H ℂ)
    (x : N → ℂ) (y : O → ℂ) (lam eta : ℂ) :
    P*(laurentWeight x y (A*X*B)-eta • poleWeight x y lam (A*X*B))*Q =
      P*laurentWeight x y (A*X*B)*Q-
      eta • ((P*diagonal (fun n => (x n-lam)⁻¹)*A)*X*
        (B*diagonal (fun o => (y o-lam)⁻¹)*Q)) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,project_pole]

end Projection

section Free
variable {G N : Type} [Fintype G] [Fintype N]
  [DecidableEq G] [DecidableEq N]

/-- Generalization of the verified selected-moment lemma to the
actual free F coefficients of the paper. No projected entries are
declared independent: the projection is exactly F*V. -/
theorem free_selected_moment (s : G → ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (F : Matrix (Output s) (Index s 1) ℂ)
    (d : N → ℂ) (c : Input s → Index s 1)
    (hc : ∀ n i,d n*evaluation s 1 x alpha n (colIndex s 1 i)=
      evaluation s 1 x alpha n (c i)) :
    (F*V)*diagonal d*columns s 1 x alpha=F.submatrix id c := by
  have hE : diagonal d*columns s 1 x alpha =
      (evaluation s 1 x alpha).submatrix id c := by
    ext n i
    rw [Matrix.diagonal_mul]
    exact hc n i
  have hI : V*(evaluation s 1 x alpha).submatrix id c=selector c := by
    ext j i
    change (V*evaluation s 1 x alpha) j (c i)=(if j=c i then 1 else 0)
    rw [hV,Matrix.one_apply]
  rw [Matrix.mul_assoc (F*V),hE,Matrix.mul_assoc F,hI]
  ext o i
  exact right_select F c o i

/-- The free columns outside the four prescribed moment sets may
vary, while the two annihilating moments and two insertion moments
remain EXACTLY those of the original two-shift operator. -/
theorem free_preserves_moments (s : G → ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s 1) N ℂ)
    (hV : V*evaluation s 1 x alpha=1)
    (hx : ∀ n,x n≠0)
    (F : Matrix (Output s) (Index s 1) ℂ)
    (h0 : ∀ o i,F o (colIndex s 1 i)=0)
    (h1 : ∀ o i,F o (oneIndex s 1 i)=0)
    (hm : ∀ o i,F o (rowIndex s 1 (low s i))=
      (if o=low s i then 1 else 0))
    (h2 : ∀ o i,F o (rowIndex s 1 (high s i))=
      (if o=high s i then 1 else 0)) :
    (F*V)*columns s 1 x alpha=0 ∧
    (F*V)*diagonal x*columns s 1 x alpha=0 ∧
    (F*V)*diagonal (fun n => (x n)⁻¹)*columns s 1 x alpha=selector (low s) ∧
    (F*V)*diagonal (fun n => (x n)^2)*columns s 1 x alpha=selector (high s) := by
  have e0 := free_selected_moment s x alpha V hV F (fun _ => 1)
    (colIndex s 1) (fun n i => one_mul _)
  simp only [Matrix.diagonal_one,Matrix.mul_one] at e0
  refine ⟨?_,?_,?_,?_⟩
  · rw [e0]
    ext o i
    exact h0 o i
  · rw [free_selected_moment s x alpha V hV F x (oneIndex s 1)
      (fun n i => eval_one s 1 x alpha n i)]
    ext o i
    exact h1 o i
  · rw [free_selected_moment s x alpha V hV F (fun n => (x n)⁻¹)
      (rowIndex s 1 ∘ low s) (fun n i => eval_inverse s 1 x alpha n i (hx n))]
    ext o i
    exact hm o i
  · rw [free_selected_moment s x alpha V hV F (fun n => (x n)^2)
      (rowIndex s 1 ∘ high s) (fun n i => eval_two s 1 x alpha n i)]
    ext o i
    exact h2 o i

end Free

#print axioms pole_divided
#print axioms divided_pole_weight
#print axioms divided_repair_weight
#print axioms project_pole
#print axioms project_repair
#print axioms free_selected_moment
#print axioms free_preserves_moments
end ResearchVerification.Friedland.RectH2.RationalPoleProjection
