import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionFirstAxisPacket

/-! Soundness interface for overlapping first-axis windows.
Unlike the disjoint packet lemma, the support mask is arbitrary.
A stream maintains only equations known to annihilate the full
kernel; row combinations and stacking preserve that invariant.
No numerical rank calculation is trusted by this module.
-/
namespace ResearchVerification.Friedland.SquareH2.WindowKernel

open Matrix MvPolynomial
open scoped BigOperators

section Linear

variable {K : Type*} [Field K]
variable {I R S U : Type} [Fintype U]

/-- Every retained equation follows from the original matrix. -/
def SoundRows (M : Matrix I U K) (A : Matrix R U K) : Prop :=
  ∀ x : U → K, M.mulVec x = 0 → A.mulVec x = 0

theorem sound_refl (M : Matrix I U K) : SoundRows M M :=
  fun _ hx => hx

theorem sound_trans {M : Matrix I U K} {A : Matrix R U K}
    {B : Matrix S U K} (hA : SoundRows M A)
    (hB : SoundRows A B) : SoundRows M B :=
  fun x hx => hB x (hA x hx)

/-- All exact pivot and residual row operations preserve soundness. -/
theorem sound_mul [Fintype R] {M : Matrix I U K}
    {A : Matrix R U K} (hA : SoundRows M A)
    (P : Matrix S R K) : SoundRows M (P*A) := by
  intro x hx
  rw [← Matrix.mulVec_mulVec, hA x hx]
  simp

/-- Restrict to a chosen family of original or derived rows. -/
theorem sound_select {M : Matrix I U K} {A : Matrix R U K}
    (hA : SoundRows M A) (f : S → R) :
    SoundRows M (A.submatrix f id) := by
  intro x hx
  funext s
  exact congrFun (hA x hx) (f s)

/-- The old live boundary and the next window can be stacked without
assuming anything about their mutual independence. -/
theorem sound_stack {M : Matrix I U K} {A : Matrix R U K}
    {B : Matrix S U K} (hA : SoundRows M A)
    (hB : SoundRows M B) :
    SoundRows M (fun i j => Sum.elim (fun r => A r j) (fun s => B s j) i :
      Matrix (R ⊕ S) U K) := by
  intro x hx
  funext i
  cases i with
  | inl r => exact congrFun (hA x hx) r
  | inr s => exact congrFun (hB x hx) s

/-- Back-substitution, using the largest still nonzero coordinate.
No dense inverse of the original matrix is needed. -/
theorem triangular_zero {N : ℕ} (T : Matrix (Fin N) (Fin N) K)
    (htri : ∀ i j, j < i → T i j=0)
    (hdiag : ∀ i, T i i ≠ 0)
    (x : Fin N → K) (hx : T.mulVec x=0) : x=0 := by
  classical
  funext i
  change x i=0
  by_contra hi
  let S := Finset.univ.filter (fun j : Fin N => x j ≠ 0)
  have hS : S.Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let b := S.max' hS
  have hb : b ∈ S := Finset.max'_mem S hS
  have hb0 : x b ≠ 0 := (Finset.mem_filter.mp hb).2
  have hafter (j : Fin N) (hj : b < j) : x j=0 := by
    by_contra hn
    have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    exact (not_le_of_gt hj) (Finset.le_max' S j hm)
  have H : (∑ j : Fin N,T b j*x j)=0 := by
    simpa [Matrix.mulVec,dotProduct] using congrFun hx b
  rw [Finset.sum_eq_single b] at H
  · exact (mul_ne_zero (hdiag b) hb0) H
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hjl|hjg
    · rw [htri b j hjl,zero_mul]
    · rw [hafter j hjg,mul_zero]
  · intro hn
    exact (hn (Finset.mem_univ b)).elim

/-- Streaming elimination emits one sound pivot row per departed
coordinate, and each such row vanishes on all earlier coordinates. -/
theorem injective_of_sound_triangular {N : ℕ}
    (M : Matrix I (Fin N) K) (T : Matrix (Fin N) (Fin N) K)
    (hs : SoundRows M T)
    (htri : ∀ i j, j < i → T i j=0)
    (hdiag : ∀ i, T i i ≠ 0) :
    Function.Injective M.mulVec := by
  intro x y he
  have hv : M.mulVec (x-y)=0 := by
    rw [Matrix.mulVec_sub,he,sub_self]
  exact sub_eq_zero.mp (triangular_zero T htri hdiag (x-y) (hs _ hv))

end Linear

section Mask

variable {I U : Type}

noncomputable def masked (M : Matrix I U ℂ) (keep : I → U → Bool) (t : ℂ) :
    Matrix I U ℂ :=
  fun i j => if keep i j then M i j else t*M i j

noncomputable def family (M : Matrix I U ℂ) (keep : I → U → Bool) :
    Matrix I U (MvPolynomial Unit ℂ) :=
  fun i j => if keep i j then C (M i j) else X ()*C (M i j)

theorem eval_family (M : Matrix I U ℂ) (keep : I → U → Bool) (t : ℂ) :
    (family M keep).map (eval (fun _ : Unit => t)) = masked M keep t := by
  ext i j
  by_cases h : keep i j <;> simp [family,masked,h]

/-- The arbitrary mask at zero can have overlapping windows.
Its full column rank, once certified, persists at some nonzero
parameter. This is the exact polynomial lifting needed here. -/
theorem exists_window_parameter [Fintype I] [Fintype U]
    (M : Matrix I U ℂ) (keep : I → U → Bool)
    (h : Function.Injective (masked M keep 0).mulVec) :
    ∃ t : ℂ,t ≠ 0 ∧ Function.Injective (masked M keep t).mulVec := by
  have h0 : Function.Injective
      ((family M keep).map (eval (fun _ : Unit => (0:ℂ)))).mulVec := by
    rw [eval_family]
    exact h
  obtain ⟨Q,hQ,hgood⟩ := SubmissionPacket.injectivity_polynomial
    (family M keep) (fun _ => 0) h0
  have hn : Q*X () ≠ 0 := mul_ne_zero hQ (X_ne_zero ())
  have hex : ∃ v : Unit → ℂ,eval v (Q*X ()) ≠ 0 := by
    by_contra! H
    apply hn
    apply MvPolynomial.funext
    intro v
    rw [H v,map_zero]
  obtain ⟨v,hv⟩ := hex
  rw [map_mul,eval_X] at hv
  have hc : v=(fun _ => v ()) := by funext i; cases i; rfl
  refine ⟨v (), (mul_ne_zero_iff.mp hv).2,?_⟩
  have hi := hgood v (mul_ne_zero_iff.mp hv).1
  rw [hc,eval_family] at hi
  exact hi

end Mask

#print axioms sound_mul
#print axioms sound_stack
#print axioms sound_select
#print axioms injective_of_sound_triangular
#print axioms exists_window_parameter
end ResearchVerification.Friedland.SquareH2.WindowKernel
