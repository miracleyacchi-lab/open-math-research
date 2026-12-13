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
      · simp [hi,hj]; ring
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

section SecondaryCoordinates
open scoped BigOperators

/-- Canonical paper §4: for a gap-one block the last input of the
short path reads exactly the unique kernel coordinate at right
coordinate zero. All other entries in that row vanish. This is
the donor-label identity before any new coefficients are chosen. -/
theorem gap_one_terminal (l : ℕ) (X : In l (l+1) → ℂ)
    (hX : (pair l (l+1)).mulVec X=0) :
    ∃ z : ℂ, ∀ j : Fin (l+1),
      X (⟨l,by omega⟩,j)=if j.val=0 then (-1:ℂ)^l*z else 0 := by
  obtain ⟨Z,hZ⟩ := CanonicalMatrix.actual_kernel_parameters l (l+1) X hX
  let j0 : Fin (l+1-l) := ⟨0,by omega⟩
  refine ⟨Z j0,?_⟩
  intro j
  calc
    X (⟨l,by omega⟩,j) = pad l (l+1) X l j.val :=
      (pad_at l (l+1) X (⟨l,by omega⟩,j)).symm
    _ = lift l (l+1) Z l j.val := hZ l j.val
    _ = _ := by
      by_cases hj : j.val=0
      · have hi : l≤l+j.val ∧ l+j.val<l+1 := by omega
        simp [lift,paddedParameter,hj,j0,hi]
      · have hi : ¬(l≤l+j.val ∧ l+j.val<l+1) := by omega
        simp [lift,paddedParameter,hi,hj]

/-- The literal dual anti-diagonal coordinates for the cokernel of
the original secondary path pair. Swapping the two axes converts
them into the already constructed kernel of the transposed pair. -/
def cokernelCovector (l s : ℕ) (z : Fin (l-s) → ℂ) : Out l s → ℂ :=
  fun q => finiteLift s l z (q.2,q.1)

/-- Each of the original anti-diagonal functionals annihilates the
whole image of the secondary map. In particular, a cokernel test
is not an extra independent equation on its input entries. -/
theorem cokernelCovector_transpose_zero (l s : ℕ) (z : Fin (l-s) → ℂ) :
    (pair l s).transpose.mulVec (cokernelCovector l s z)=0 := by
  classical
  funext q
  change (∑ u : Out l s,pair l s u q*finiteLift s l z (u.2,u.1))=0
  let e : Out l s ≃ In s l := Equiv.prodComm _ _
  calc
    _ = ∑ u : Out l s,pair s l (q.2,q.1) (e u)*finiteLift s l z (e u) := by
      apply Finset.sum_congr rfl
      intro u _
      change pair l s u q*finiteLift s l z (u.2,u.1)=
        pair s l (q.2,q.1) (u.2,u.1)*finiteLift s l z (u.2,u.1)
      rw [transpose_entry]
    _ = ∑ u : In s l,pair s l (q.2,q.1) u*finiteLift s l z u :=
      e.sum_comp _
    _ = 0 := congrFun (finiteLift_kernel s l z) (q.2,q.1)

/-- Evaluate a genuine secondary cokernel covector on an image
vector: the result is zero, by the transpose-kernel identity.
The arbitrary vector X is unrestricted. -/
theorem cokernelCovector_annihilates (l s : ℕ)
    (z : Fin (l-s) → ℂ) (X : In l s → ℂ) :
    (∑ u : Out l s,cokernelCovector l s z u*((pair l s).mulVec X) u)=0 := by
  classical
  change (∑ u : Out l s,cokernelCovector l s z u*
    (∑ q : In l s,pair l s u q*X q))=0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro q _
  calc
    _ = (∑ u : Out l s,pair l s u q*cokernelCovector l s z u)*X q := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = 0 := by
      have hz : (∑ u : Out l s,pair l s u q*cokernelCovector l s z u)=0 :=
        congrFun (cokernelCovector_transpose_zero l s z) q
      rw [hz,zero_mul]

end SecondaryCoordinates

#print axioms gap_one_terminal
#print axioms cokernelCovector_transpose_zero
#print axioms cokernelCovector_annihilates
#print axioms finiteLift_kernel
#print axioms toKernel_bijective
#print axioms finiteKernelEquiv
#print axioms kernel_dimension
#print axioms rank_dimension
#print axioms cokernel_dimension
end ResearchVerification.Friedland.RectH2.PathDimensions
