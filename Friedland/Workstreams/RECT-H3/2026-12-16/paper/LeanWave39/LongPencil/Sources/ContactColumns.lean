import ContactOpen

/-!  A common polynomial chart for independent columns and for the
uneliminated cotangent blocks of MARKED / LOWER34. -/

namespace RectangularH3.Contact
open MvPolynomial
open scoped Matrix

variable {I J σ K : Type*} [Field K] [Fintype I] [Fintype J]

theorem mulVec_injective_iff_transpose_surjective (A : Matrix I J K) :
    Function.Injective A.mulVec ↔ Function.Surjective Aᵀ.mulVec := by
  classical
  constructor
  · intro h
    have hinj : Function.Injective A.mulVecLin := h
    obtain ⟨g,hg⟩ := A.mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hinj)
    have hg' : LinearMap.toMatrix' g * A = 1 := by
      simpa only [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin',
        LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hg
    refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨(LinearMap.toMatrix' g)ᵀ,?_⟩
    rw [← Matrix.transpose_mul,hg',Matrix.transpose_one]
  · intro h
    obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
    have hleft : Bᵀ * A = 1 := by
      simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one]
        using congrArg Matrix.transpose hB
    intro x y hxy
    have ht := congrArg Bᵀ.mulVec hxy
    simpa only [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec] using ht

theorem generic_injective (M : Matrix I J (MvPolynomial σ K))
    (h : ∃ x : σ → K, Function.Injective (M.map (eval x)).mulVec) :
    Generic (fun x : σ → K => Function.Injective (M.map (eval x)).mulVec) := by
  have hs : ∃ x : σ → K, Function.Surjective (Mᵀ.map (eval x)).mulVec := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,(mulVec_injective_iff_transpose_surjective _).mp hx⟩
  apply (generic_surjective Mᵀ hs).mono
  intro x hx
  exact (mulVec_injective_iff_transpose_surjective _).mpr hx

/-- If a matrix in a pivot chart is obtained by clearing one denominator,
its column test can be forced generically, *together* with chart validity.
No statement that a modular nullity is constant is used. -/
theorem generic_injective_chart
    (M : Matrix I J (MvPolynomial σ K)) (D : MvPolynomial σ K)
    (B : (σ → K) → Matrix I J K)
    (hclear : ∀ x, eval x D ≠ 0 → M.map (eval x) = (eval x D) • B x)
    (h : ∃ x : σ → K, eval x D ≠ 0 ∧ Function.Injective (B x).mulVec) :
    Generic (fun x => eval x D ≠ 0 ∧ Function.Injective (B x).mulVec) := by
  obtain ⟨x,hD,hx⟩ := h
  have hd : D ≠ 0 := by intro hd; rw [hd,map_zero] at hD; exact hD rfl
  have hg : Generic (fun y : σ → K => eval y D ≠ 0) := ⟨D,hd,fun _ h => h⟩
  have hm : Function.Injective (M.map (eval x)).mulVec := by
    rw [hclear x hD]
    intro v w hvw
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at hvw
    exact hx (smul_right_injective _ hD hvw)
  apply (hg.and (generic_injective M ⟨x,hm⟩)).mono
  rintro y ⟨hy,hi⟩
  refine ⟨hy,?_⟩
  rw [hclear y hy] at hi
  intro v w hvw
  apply hi
  rw [Matrix.smul_mulVec,Matrix.smul_mulVec,hvw]

/-- A family of separately witnessed ordered tests with one shared
parameter space, allowing independent (nonzero) pivot charts. -/
theorem simultaneous_ordered_blocks [Infinite K] {T : Type*} [Fintype T]
    {U V : T → Type*} [∀ t, Fintype (U t)] [∀ t, Fintype (V t)]
    (M : ∀ t, Matrix (U t) (V t) (MvPolynomial σ K)) (D : T → MvPolynomial σ K)
    (B : ∀ t, (σ → K) → Matrix (U t) (V t) K)
    (hclear : ∀ t x, eval x (D t) ≠ 0 → (M t).map (eval x) = (eval x (D t)) • B t x)
    (h : ∀ t, ∃ x, eval x (D t) ≠ 0 ∧ Function.Injective (B t x).mulVec)
    (P : (σ → K) → Prop) (g : Generic P) :
    ∃ x, P x ∧ ∀ t, eval x (D t) ≠ 0 ∧ Function.Injective (B t x).mulVec := by
  exact (g.and (generic_forall (fun t =>
    generic_injective_chart (M t) (D t) (B t) (hclear t) (h t)))).nonempty

#print axioms simultaneous_ordered_blocks
end RectangularH3.Contact
