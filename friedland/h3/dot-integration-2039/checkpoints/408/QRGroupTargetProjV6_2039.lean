import QRGroupCorrLinearV4_2039

/- Exact actual unit range and receiver-span projection. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K U G P D H:Type*} [Field K]
variable [Fintype U] [Fintype G] [Fintype P] [Fintype H]
variable [DecidableEq G] [DecidableEq D]

def qrTargetSpanMatrix2039 (B:Matrix P D K) (good:Finset D):
    Matrix D (P⊕↥good) K
  | d,.inl p=>B p d
  | d,.inr e=>if d=e.val then 1 else 0

/-- The actual elementary group corrections are members of a real
    linear range; summing them with chosen receiver coefficients does
    not invent any private independent variables. -/
theorem qrGroupTargetProjected2039
    (Q:Matrix G U K) (B:Matrix P D K) (C:H→Matrix (U⊕G) D K)
    (good:G→Finset D)
    (onto:∀g,Function.Surjective (qrTargetSpanMatrix2039 B (good g)).mulVec)
    (units:∀g (d:↥(good g)),qrGroupUnit2039 (K:=K) g d.val∈
      LinearMap.range (qrGroupCorrLin2039 Q C)) :
    ∀ S:Matrix G D K,∃Y:Matrix G P K,∃l:H→K,
      Y*B+qrGroupSum2039 Q (∑h,l h • C h)=S := by
  classical
  intro S
  choose v hv using fun g=>onto g (S g)
  let Y:Matrix G P K:=fun g p=>v g (.inl p)
  let W:Matrix G D K:=∑g:G,∑d:↥(good g),v g (.inr d) • qrGroupUnit2039 g d.val
  have hW:W∈LinearMap.range (qrGroupCorrLin2039 Q C):=by
    apply Submodule.sum_mem
    intro g _
    apply Submodule.sum_mem
    intro d _
    exact Submodule.smul_mem _ _ (units g d)
  obtain ⟨l,hl⟩:=hW
  refine ⟨Y,l,?_⟩
  change qrGroupCorrLin2039 Q C l=W at hl
  change Y*B+qrGroupCorrLin2039 Q C l=S
  rw [hl]
  ext g j
  have w:=congrFun (hv g) j
  change (∑x:P⊕↥(good g),qrTargetSpanMatrix2039 B (good g) j x*v g x)=S g j at w
  rw [Fintype.sum_sum_type] at w
  simp only [qrTargetSpanMatrix2039] at w
  simp only [Matrix.add_apply, Y, W, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, qrGroupUnit2039]
  have h (i:G) (ne:i≠g) :
      (∑d:↥(good i),v i (.inr d)*(if g=i ∧ j=d.val then (1:K) else 0))=0 := by
    simp [Ne.symm ne]
  rw [Finset.sum_eq_single g]
  · simp only [true_and] at *
    change (∑p:P,v g (.inl p)*B p j)+(∑d:↥(good g),v g (.inr d)*(if j=d.val then 1 else 0))=S g j
    simpa only [mul_comm] using w
  · intro i _ ne; exact h i ne
  · simp

variable [Fintype D] [DecidableEq U]

theorem qrGroupTargetAmbient2039
    (Q:Matrix G U K) (B:Matrix P D K) (C:H→Matrix (U⊕G) D K)
    (good:G→Finset D)
    (onto:∀g,Function.Surjective (qrTargetSpanMatrix2039 B (good g)).mulVec)
    (units:∀g (d:↥(good g)),qrGroupUnit2039 (K:=K) g d.val∈
      LinearMap.range (qrGroupCorrLin2039 Q C)) :
    Function.Surjective (augmentMatrix (qrGroupFree2039 Q) B C).mulVec :=
  qrGroupAmbientSurj2039 Q B C (qrGroupTargetProjected2039 Q B C good onto units)


#print axioms qrGroupTargetProjected2039
#print axioms qrGroupTargetAmbient2039
end
end RectangularH3.FBOriginalV24
