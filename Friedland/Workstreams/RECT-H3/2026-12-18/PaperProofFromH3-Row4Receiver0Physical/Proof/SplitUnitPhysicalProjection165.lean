import SplitUnitAllOrigin165
import SplitReceiver39_164
import SplitNestedThird164
import SplitCommon154

namespace RectangularH3.SmallWide.Split165
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.Packet.Star RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split162.Pilot RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split164 RectangularH3.SmallWide.Split164.Pilot2527
noncomputable section

theorem unit_projected_origin
    (A : Fin 40 ⊕ Fin 26 ≃ Fin 66) (B : RecFrame) (p : Params → ℂ)
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hF : ∀ g, QuotientSplit (labels (midRaw p) (lab roster g)) (Hc (frames A B) p g))
    (hP : ∀ i (j : Pick i), (((labels (midRaw p) (lab roster i))*
      Hc (frames A B) p (next i)).submatrix j id).det≠0)
    (hz : ∀ t : Exterior roster next 0,vecMul (z t.val) G=axis (thirdAssigned 0 t.val))
    (s : Fin 30) (j : Fin 27) :
    let y := midRaw p
    let F := (polyHead (b:=66) B (markRows (lab roster 0))).map (eval p)
    box (axis 0) (y (unitMarks s j)) (z (unitThirdMark s j)) ∈ sameRaw roster next address y z ∧
    pair (vecMul (y (unitMarks s j)) F) (vecMul (z (unitThirdMark s j)) G) =
      pair (((unitMatrix B s).map (eval p)).col j) (axis (slots s)) := by
  refine ⟨verified_unit_origin _ p z hF hP s j,?_⟩
  have he : lab roster (0:Fin 15) = Split162.Pilot.own := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (roster ⟨0,(i : Fin (m 0))⟩).val=i.val
    simpa only [show RectangularH3.SmallWide.Split158.Pilot.p 0=0 by decide,zero_add] using
      (roster_number 0 i)
  have hmat := congrArg (fun u : Fin 39 ↪ Fin 593 =>
    (polyHead (b:=66) (s:=39) B (markRows u)).map (eval p)) he
  have hcol := unitMatrix_col B s p j
  exact congrArg₂ pair
    (show vecMul (midRaw p (unitMarks s j))
      ((polyHead (b:=66) B (markRows (lab roster 0))).map (eval p)) =
      ((unitMatrix B s).map (eval p)).col j from hmat.symm ▸ hcol.symm)
    (unit_third_factor_of_full z G hz s j)

#print axioms unit_projected_origin
end
end RectangularH3.SmallWide.Split165
