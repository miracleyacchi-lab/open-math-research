import SplitFullChart165
import SplitUnitRecognize165
import SplitUnitRuleRead165
import SplitUnitThirdActual165

namespace RectangularH3.SmallWide.Split165
open Matrix RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split162.Pilot
noncomputable section

theorem recognized_origin (F : Frames) (p : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw p) (lab roster g)) (Hc F p g))
    (hP : ∀ i (j : Pick i),
        (((labels (midRaw p) (lab roster i))*Hc F p (next i)).submatrix j id).det≠0)
    (middle eval : Fin 593) (hr : RecognizedUnit middle.val eval.val) :
    box (axis 0) (midRaw p middle) (z eval) ∈ sameRaw roster next address (midRaw p) z := by
  cases hr with
  | ordinary e =>
    have h : middle=eval := Fin.ext e
    subst eval
    exact unit_ordinary_origin middle _ _
  | coreRow q v j hm he hI =>
    have h := unit_core_or_plain_origin q v j (midRaw p) z
      (Hc F p (next q.owner)) (hF _) (hP _ (inPart (coreFrame q v))) hI
    have hm' : lab roster q.owner (coreSelected q v j)=middle := Fin.ext hm
    have he' : lab roster q.owner (coreEval q v)=eval := Fin.ext he
    rwa [hm',he'] at h
  | earlierRow q v j hv hm he hI =>
    have h := unit_earlier_origin q v hv j (midRaw p) z
      (Hc F p (next q.owner)) (hF _) (hP _ (inPart (tailFrame q v hv))) hI
    have hm' : lab roster q.owner (tailSelected q v j)=middle := Fin.ext hm
    have he' : lab roster q.owner (tailEval q v)=eval := Fin.ext he
    rwa [hm',he'] at h

theorem verified_unit_origin (F : Frames) (p : Params → ℂ) (z : ListOf 593 118)
    (hF : ∀ g, QuotientSplit (labels (midRaw p) (lab roster g)) (Hc F p g))
    (hP : ∀ i (j : Pick i),
        (((labels (midRaw p) (lab roster i))*Hc F p (next i)).submatrix j id).det≠0)
    (s : Fin 30) (j : Fin 27) :
    box (axis 0) (midRaw p (unitMarks s j)) (z (unitThirdMark s j)) ∈
      sameRaw roster next address (midRaw p) z := by
  apply recognized_origin F p z hF hP
  apply unitRule_recognized
  rw [unit_third_mark_receipt,getElem!_pos _ _ (by rw [(unitAll s).1]; exact j.isLt)]
  exact all_810_unit_rules s j

#print axioms verified_unit_origin
end
end RectangularH3.SmallWide.Split165
