import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RectangularH3.PaperOuter44.Receiver
open MvPolynomial
noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The physical denominator product of one evaluation row. -/
def nearDen {A : Type*} [CommRing A] (s : J → A) (i : J) : A :=
  ∏ j ∈ Finset.univ.erase i, (s j-s i)

/-- A specific OUTER numerator on the actual source labels: leave out
the diagonal 0/0 term, and cancel the jth slope gap before evaluation. -/
def nearClearPart {A : Type*} [CommRing A] (s v w y : J → A) (i : J) : A :=
  ∑ j ∈ Finset.univ.erase i,
    w j*(v j-v i)*y j*(∏ l ∈ (Finset.univ.erase i).erase j, (s l-s i))

theorem near_den_ne (s : J → ℂ) (hs : Function.Injective s) (i : J) :
    nearDen s i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  exact sub_ne_zero.mpr (hs.ne (Finset.mem_erase.mp hj).1)

theorem near_clear_part_eq (s v w y : J → ℂ) (hs : Function.Injective s) (i : J) :
    nearClearPart s v w y i =
      nearDen s i * (∑ j, w j*((v j-v i)/(s j-s i))*y j) := by
  unfold nearClearPart
  have herz : ∑ j ∈ Finset.univ.erase i, w j*((v j-v i)/(s j-s i))*y j =
      ∑ j : J, w j*((v j-v i)/(s j-s i))*y j := by
    have := Finset.sum_erase_add
      (s:=Finset.univ) (fun j : J => w j*((v j-v i)/(s j-s i))*y j)
      (Finset.mem_univ i)
    simpa only [sub_self,zero_div,mul_zero,zero_mul,add_zero] using this
  rw [← herz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : s j-s i ≠ 0 := sub_ne_zero.mpr (hs.ne (Finset.mem_erase.mp hj).1)
  have hp : (s j-s i)*(∏ l ∈ (Finset.univ.erase i).erase j, (s l-s i)) =
      nearDen s i := Finset.mul_prod_erase (Finset.univ.erase i) (fun l => s l-s i) hj
  rw [← hp]
  field_simp [hne]

/-- Entrywise evaluation of the physical numerator commutes with the
same source-ring specialization used by all groups. -/
theorem near_eval_clear_part {σ : Type*}
    (s v w y : J → MvPolynomial σ ℂ) (x : σ → ℂ) (i : J) :
    eval x (nearClearPart s v w y i) =
      nearClearPart (eval x ∘ s) (eval x ∘ v) (eval x ∘ w) (eval x ∘ y) i := by
  simp [nearClearPart,map_sum,map_prod,map_sub,map_mul]

#print axioms near_clear_part_eq
#print axioms near_eval_clear_part
end
end RectangularH3.PaperOuter44.Receiver
