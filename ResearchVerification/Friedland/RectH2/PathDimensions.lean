import ResearchVerification.Friedland.RectH2.CanonicalMatrix

/-! Paper §4: turn the actual anti-diagonal coordinates into a linear
isomorphism. Both the rank and the quotient dimension follow by rank-nullity,
with no positivity assumption on either path length. -/
namespace ResearchVerification.Friedland.RectH2.PathDimensions

open Module CanonicalMatrix PathPencil

def finiteLift (l s : ℕ) (z : Fin (s-l) → ℂ) : In l s → ℂ :=
  fun q => lift l s z q.1.val q.2.val

theorem pad_finiteLift (l s : ℕ) (z : Fin (s-l) → ℂ) :
    pad l s (finiteLift l s z)=lift l s z := by
  funext i j
  by_cases hi : i < l+1
  · by_cases hj : j < s
    · simp [pad,finiteLift,hi,hj]
    · have H := lift_supported l s z i j (Or.inr (le_of_not_gt hj))
      simp [pad,hi,hj,H]
  · have H := lift_supported l s z i j (Or.inl (by omega))
    simp [pad,hi,H]

theorem finiteLift_kernel (l s : ℕ) (z : Fin (s-l) → ℂ) :
    (pair l s).mulVec (finiteLift l s z)=0 := by
  apply (CanonicalMatrix.kernel_iff l s _).mpr
  rw [pad_finiteLift]
  exact lift_kernel l s z

noncomputable def toKernel (l s : ℕ) :
    (Fin (s-l) → ℂ) →ₗ[ℂ] LinearMap.ker (pair l s).mulVecLin where
  toFun z := ⟨finiteLift l s z,LinearMap.mem_ker.mpr (finiteLift_kernel l s z)⟩
  map_add' z w := by
    apply Subtype.ext
    funext q
    change lift l s (z+w) q.1.val q.2.val =
      lift l s z q.1.val q.2.val+lift l s w q.1.val q.2.val
    unfold lift paddedParameter
    by_cases hi : q.1.val ≤ l
    · by_cases hj : l ≤ q.1.val+q.2.val ∧ q.1.val+q.2.val < s
      · simp [hi,hj,mul_add]
      · simp [hi,hj]
    · simp [hi]
  map_smul' c z := by
    apply Subtype.ext
    funext q
    change lift l s (c • z) q.1.val q.2.val =
      c*lift l s z q.1.val q.2.val
    unfold lift paddedParameter
    by_cases hi : q.1.val ≤ l
    · by_cases hj : l ≤ q.1.val+q.2.val ∧ q.1.val+q.2.val < s
      · simp [hi,hj] <;> ring
      · simp [hi,hj]
    · simp [hi]

theorem toKernel_bijective (l s : ℕ) :
    Function.Bijective (toKernel l s) := by
  constructor
  · intro z w h
    have hf : finiteLift l s z=finiteLift l s w := congrArg Subtype.val h
    have hp := congrArg (pad l s) hf
    simp only [pad_finiteLift] at hp
    exact lift_injective l s hp
  · intro x
    have hk : (pair l s).mulVec x.val=0 := LinearMap.mem_ker.mp x.property
    obtain ⟨z,hz⟩ := exists_lift (pad_supported l s x.val)
      ((CanonicalMatrix.kernel_iff l s x.val).mp hk)
    refine ⟨z,Subtype.ext ?_⟩
    funext q
    change lift l s z q.1.val q.2.val=x.val q
    rw [hz,pad_at]

noncomputable def finiteKernelEquiv (l s : ℕ) :
    (Fin (s-l) → ℂ) ≃ₗ[ℂ] LinearMap.ker (pair l s).mulVecLin :=
  LinearEquiv.ofBijective (toKernel l s) (toKernel_bijective l s)

theorem kernel_dimension (l s : ℕ) :
    finrank ℂ (LinearMap.ker (pair l s).mulVecLin)=s-l := by
  rw [← (finiteKernelEquiv l s).finrank_eq]
  simp [Module.finrank_fintype_fun_eq_card]

theorem rank_dimension (l s : ℕ) :
    finrank ℂ (LinearMap.range (pair l s).mulVecLin)=min ((l+1)*s) (l*(s+1)) := by
  have H := (pair l s).mulVecLin.finrank_range_add_finrank_ker
  rw [kernel_dimension] at H
  have hI : finrank ℂ (In l s → ℂ)=(l+1)*s := by
    simp [In,Module.finrank_fintype_fun_eq_card]
  rw [hI] at H
  simp only [Nat.add_mul,Nat.mul_add,one_mul,mul_one] at H ⊢
  by_cases h : l ≤ s
  · rw [min_eq_right (by omega)]
    omega
  · rw [min_eq_left (by omega)]
    omega

/-- Exact deficiency of the image in the original target space. -/
theorem cokernel_dimension (l s : ℕ) :
    finrank ℂ ((Out l s → ℂ) ⧸ LinearMap.range (pair l s).mulVecLin)=l-s := by
  rw [Submodule.finrank_quotient,rank_dimension]
  have hO : finrank ℂ (Out l s → ℂ)=l*(s+1) := by
    simp [Out,Module.finrank_fintype_fun_eq_card]
  rw [hO]
  simp only [Nat.add_mul,Nat.mul_add,one_mul,mul_one]
  by_cases h : l ≤ s
  · rw [min_eq_right (by omega)]
    omega
  · rw [min_eq_left (by omega)]
    omega

#print axioms finiteLift_kernel
#print axioms toKernel_bijective
#print axioms finiteKernelEquiv
#print axioms kernel_dimension
#print axioms rank_dimension
#print axioms cokernel_dimension
end ResearchVerification.Friedland.RectH2.PathDimensions
