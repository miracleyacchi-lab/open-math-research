import FAV24DeletedPairAdjugate2039

open Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section
variable {R G I J : Type*} [CommRing R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- The true f receiver rows of the common baseline, before any
cancellation. Every column remains its actual original label. -/
def trueReceiverRows2039 (M : Matrix (G×I) J R) (f : G) : Matrix I J R :=
  fun i j=>M (f,i) j

/-- The local adjugate relation on a selected retained receiver minor
is an exact relation in the full actual baseline, because its support
is confined to genuine columns tagged f. No projected arbitrary column. -/
theorem deletedPair_globalCancel2039 (M : Matrix (G×I) J R) (tag : J→G)
    (support : ∀g i j,tag j≠g→M (g,i) j=0)
    (f : G) (e : I↪J) (q : J)
    (he : ∀i,tag (e i)=f) (hq : tag q=f) :
    M.mulVec (deletedPairKernel2039 (trueReceiverRows2039 M f) e q)=0 := by
  classical
  funext x
  rcases x with ⟨g,i⟩
  by_cases hg:g=f
  · subst g
    exact congrFun (deletedPairKernel_cancel2039 (trueReceiverRows2039 M f) e q) i
  · change (∑j:J,M (g,i) j*deletedPairKernel2039 (trueReceiverRows2039 M f) e q j)=0
    apply Finset.sum_eq_zero
    intro j _
    by_cases ht:tag j=f
    · rw [support g i j (fun eq=>hg (eq.symm.trans ht)),zero_mul]
    · have outside : j∉Set.range e := by
        rintro ⟨v,rfl⟩
        exact ht (he v)
      have hne:j≠q := fun eq=>ht ((congrArg tag eq).trans hq)
      rw [deletedPairKernel_private2039 _ _ _ _ outside,if_neg hne,mul_zero]

/-- Actual column append with independent nonzero scaling of special
columns preserves surjectivity of the whole shared physical matrix. -/
theorem fromCols_scaledSpecial_surj2039 {K : Type*} [Fintype K]
    (A : Matrix I J ℂ) (B : Matrix I K ℂ) (scale : K→ℂ)
    (nz : ∀q,scale q≠0) (fill : Function.Surjective (A.fromCols B).mulVec) :
    Function.Surjective (A.fromCols (fun i q=>B i q*scale q)).mulVec := by
  classical
  intro x
  obtain ⟨v,hv⟩ := fill x
  let w : J⊕K→ℂ := Sum.elim (fun j=>v (.inl j)) (fun q=> (scale q)⁻¹*v (.inr q))
  refine ⟨w,?_⟩
  rw [Matrix.fromCols_mulVec] at hv ⊢
  change A.mulVec (fun j=>v (.inl j))+
    (fun i q=>B i q*scale q : Matrix I K ℂ).mulVec (fun q=>(scale q)⁻¹*v (.inr q))=x
  have hs : (fun i q=>B i q*scale q : Matrix I K ℂ).mulVec
      (fun q=>(scale q)⁻¹*v (.inr q))=B.mulVec (fun q=>v (.inr q)) := by
    ext i
    change (∑q:K,(B i q*scale q)*((scale q)⁻¹*v (.inr q)))=∑q:K,B i q*v (.inr q)
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_assoc,mul_inv_cancel_left₀ (nz q)]
  rw [hs]
  exact hv

#print axioms deletedPair_globalCancel2039
#print axioms fromCols_scaledSpecial_surj2039
end
end RectangularH3.FA2039S
