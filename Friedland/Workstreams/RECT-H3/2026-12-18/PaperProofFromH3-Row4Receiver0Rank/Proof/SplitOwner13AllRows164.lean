import SplitOwner13Units164
import SplitOwner13Poly164

namespace RectangularH3.SmallWide.Split164
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.SmallWide.Split161 RectangularH3.SmallWide.Split161.Pilot09
open Matrix MvPolynomial
noncomputable section

def thirdEval13 (h : Fin 6) : Rows13 h → Fin 593 :=
  Sum.elim (fun _ => lab roster donor (tag13 h)) (mark13 h)

theorem all_physical_rows13 (h : Fin 6)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40)
    (hE : ∀ j,outPart E j=fixed j)
    (hH : QuotientSplit (head14 y) (literalHeadQuotient E₁ (head14 y)))
    (hd : ((owner13 y*literalHeadQuotient E₁ (head14 y)).submatrix (inPart E) id).det≠0)
    (j : Rows13 h) :
    box (axis 0) (fun i => eval (fun x => y x.1 x.2) (polyMiddle13 h E₁ E j i))
      (z (thirdEval13 h j)) ∈ sameRaw roster next address y z := by
  let H := literalHeadQuotient E₁ (head14 y)
  rw [eval_polyMiddle13]
  rcases j with (u|u)|u
  · have hy : vecMul (coeff13 h E (owner13 y*H) (.inl u)) (owner13 y) =
        y (lab roster donor (unit13 h u)) := by
      change vecMul (Pi.single (unit13 h u) 1) (owner13 y) = _
      rw [Matrix.single_one_vecMul]
      rfl
    change box (axis 0) (vecMul (coeff13 h E (owner13 y*H) (.inl u)) (owner13 y))
      (z (lab roster donor (tag13 h))) ∈ _
    rw [hy]
    by_cases hu : u.val<h.val
    · exact actual_earlier13 h ⟨u.val,hu⟩ y z H hH E hE hd
    · have he : unit13 h u=tag13 h := by
        apply Fin.ext
        change 15+u.val=15+h.val
        have := u.isLt
        omega
      rw [he]
      exact ordinary_split_row _ _ _ _ _ _ _ _ _
  · exact actual_core13 h y z H hH E hE u
  · exact ordinary_split_row _ _ _ _ _ _ _ _ _

#print axioms all_physical_rows13
end
end RectangularH3.SmallWide.Split164
