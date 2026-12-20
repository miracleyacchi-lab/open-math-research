import PolesSameDenominator
import Mathlib.LinearAlgebra.Matrix.Notation

namespace RectangularH3.FiveCorePoles
open Matrix
open scoped Matrix BigOperators

def polesFirstSix {K : Type*} [Ring K] : Matrix (Fin 3) (Fin 6) K :=
  !![0,0,1,1,1,1;
     1,1,0,0,1,-1;
     1,-1,1,-1,0,0]

def polesExtraDirection {K : Type*} [Ring K] : Fin 6 → K := ![1,2,3,4,5,6]

/-- A single actual affine line simultaneously avoids all coordinate
planes at all target extras and all source coefficient zeros. It supplies
both x* and x′ (they may use the same affine coordinates in the two
different source/target factor spaces). -/
theorem poles_common_original_extra {K : Type*} [Field K] [CharZero K] [Infinite K]
    {n m : ℕ} (l : Fin n → Fin 6 → K) (last : Fin m → Fin 3 → K) :
    ∃ b : Fin 6 → K, (∀ u i, b i - l u i ≠ 0) ∧
      ∀ v j, (polesFirstSix.mulVec b) j + last v j ≠ 0 := by
  have hcoord : ∀ i : Fin 6, (polesExtraDirection i : K) ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [polesExtraDirection]
  have he : (polesFirstSix : Matrix (Fin 3) (Fin 6) K).mulVec polesExtraDirection = ![18,2,-2] := by
    funext i
    fin_cases i <;> norm_num [polesFirstSix,polesExtraDirection,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have hrow : ∀ j : Fin 3, ((polesFirstSix : Matrix (Fin 3) (Fin 6) K).mulVec polesExtraDirection) j ≠ 0 := by
    rw [he]
    intro j
    fin_cases j <;> norm_num
  let s : (Fin n × Fin 6) ⊕ (Fin m × Fin 3) → K :=
    Sum.elim (fun p => polesExtraDirection p.2)
      (fun p => (polesFirstSix.mulVec polesExtraDirection) p.2)
  let rhs : (Fin n × Fin 6) ⊕ (Fin m × Fin 3) → K :=
    Sum.elim (fun p => l p.1 p.2) (fun p => -last p.1 p.2)
  obtain ⟨η,_,hη⟩ := poles_choose_common_scale s rhs (fun p => by
    rcases p with p | p
    · exact hcoord p.2
    · exact hrow p.2)
  refine ⟨η • polesExtraDirection, ?_, ?_⟩
  · intro u i
    exact sub_ne_zero.mpr (hη (.inl (u,i)))
  · intro v j
    rw [Matrix.mulVec_smul]
    intro hzero
    apply hη (.inr (v,j))
    exact eq_neg_of_add_eq_zero_left hzero

#print axioms poles_common_original_extra
end RectangularH3.FiveCorePoles
