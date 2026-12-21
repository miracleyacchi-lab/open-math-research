import X2LiteralDonor0134
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RectangularH3.X2
noncomputable section

open MvPolynomial
open scoped BigOperators

variable {K B E I J σ : Type*} [Field K] [Fintype B] [DecidableEq B] [DecidableEq E]

private def clearColumn0134 (n d : B → MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ l, n l*(∏ j ∈ Finset.univ.erase l,d j)

private theorem eval_cleared_column0134 (x : σ → K)
    (n d : B → MvPolynomial σ K) (hnz : ∀ l,eval x (d l)≠0) :
    eval x (clearColumn0134 n d) =
      eval x (∏ l,d l)*∑ l,eval x (n l)/eval x (d l) := by
  unfold clearColumn0134
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l),map_mul]
  field_simp [hnz l]

def LiteralDonor0134.evalAt (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (x : σ → K) : LiteralDonor0134 K B E I J :=
  ⟨fun l => eval x (D.slope l),fun l => eval x (D.speed l),
    fun l i => eval x (D.y l i),fun l j => eval x (D.z l j)⟩

private def primaryFactor0134 (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (h : B ⊕ E) (l : B) : MvPolynomial σ K :=
  if Sum.inl l=h then 1 else D.slope (.inl l)-D.slope h

def primaryDenominator0134 (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (h : B ⊕ E) : MvPolynomial σ K := ∏ l,primaryFactor0134 D h l

def primaryNumerator0134 (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (w : B → MvPolynomial σ K) (h : B ⊕ E) (u : I × J) : MvPolynomial σ K :=
  clearColumn0134 (fun l => w l*(D.speed (.inl l)-D.speed h)*D.y (.inl l) u.1)
    (primaryFactor0134 D h) * D.z h u.2

theorem primary_numerator_sound0134 (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (w : B → MvPolynomial σ K) (x : σ → K) (h : B ⊕ E)
    (hs : Function.Injective (D.evalAt x).slope) :
    eval x (primaryDenominator0134 D h)≠0 ∧
      ∀ u,eval x (primaryNumerator0134 D w h u) =
        eval x (primaryDenominator0134 D h) *
          primaryDifference0134 (D.evalAt x) h (fun l => eval x (w l)) u := by
  have hf (l : B) : eval x (primaryFactor0134 D h l)≠0 := by
    unfold primaryFactor0134
    split
    · simp
    · rename_i hne
      rw [map_sub]
      exact sub_ne_zero.mpr (hs.ne hne)
  constructor
  · simp only [primaryDenominator0134,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun l _ => hf l)
  · intro u
    unfold primaryNumerator0134 primaryDenominator0134 primaryDifference0134
    rw [map_mul,eval_cleared_column0134 _ _ _ hf]
    rw [mul_assoc]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases he : Sum.inl l=h
    · simp [primaryFactor0134,he,LiteralDonor0134.evalAt]
    · simp only [primaryFactor0134,he,if_false,map_mul,map_sub,LiteralDonor0134.evalAt,div_eq_mul_inv]
      ring

private def secondaryFactor0134 (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (anchor : MvPolynomial σ K) (l : B) : MvPolynomial σ K :=
  D.slope (.inl l)-anchor

def secondaryDenominator0134 (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (anchor : MvPolynomial σ K) : MvPolynomial σ K := ∏ l,secondaryFactor0134 D anchor l

def secondaryNumerator0134 (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (w : B → MvPolynomial σ K) (anchor : MvPolynomial σ K) (h : E)
    (u : I × J) : MvPolynomial σ K :=
  -(clearColumn0134 (fun l => w l*D.y (.inl l) u.1)
    (secondaryFactor0134 D anchor)) * D.z (.inr h) u.2

omit [DecidableEq E] in
theorem secondary_numerator_sound0134 (D : LiteralDonor0134 (MvPolynomial σ K) B E I J)
    (w : B → MvPolynomial σ K) (anchor : MvPolynomial σ K) (x : σ → K) (h : E)
    (ha : ∀ l : B,(D.evalAt x).slope (.inl l)≠eval x anchor) :
    eval x (secondaryDenominator0134 D anchor)≠0 ∧
      ∀ u,eval x (secondaryNumerator0134 D w anchor h u) =
        eval x (secondaryDenominator0134 D anchor) *
          secondaryDifference0134 (D.evalAt x) (eval x anchor) h (fun l => eval x (w l)) u := by
  have hf (l : B) : eval x (secondaryFactor0134 D anchor l)≠0 := by
    unfold secondaryFactor0134
    rw [map_sub]
    exact sub_ne_zero.mpr (ha l)
  constructor
  · simp only [secondaryDenominator0134,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun l _ => hf l)
  · intro u
    unfold secondaryNumerator0134 secondaryDenominator0134 secondaryDifference0134
    rw [map_mul,map_neg,eval_cleared_column0134 _ _ _ hf]
    have hterm :
        (∑ l,eval x (w l*D.y (.inl l) u.1)/eval x (secondaryFactor0134 D anchor l)) =
          ∑ l,eval x (w l)*slopeDiagonal0113 (fun l => (D.evalAt x).slope (.inl l))
            (eval x anchor) l*(D.evalAt x).y (.inl l) u.1 := by
      apply Finset.sum_congr rfl
      intro l _
      simp only [secondaryFactor0134,slopeDiagonal0113,map_mul,map_sub,LiteralDonor0134.evalAt,
        div_eq_mul_inv]
      ring
    rw [hterm]
    simp only [LiteralDonor0134.evalAt]
    ring

#print axioms primary_numerator_sound0134
#print axioms secondary_numerator_sound0134

end
end RectangularH3.X2
