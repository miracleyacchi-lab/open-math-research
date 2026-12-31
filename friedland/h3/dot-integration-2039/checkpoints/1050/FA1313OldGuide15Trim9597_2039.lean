import FAOldGuideF36Trim15V1_2039
import FA1313Old9597Compatible2039

/-! SOURCE ONLY. Extend the newest fifteen-width FA trim by precisely the two
already accepted original guarded W13×13 rows 95 and 97. No geometry replay.
No use of historical incompatible JDirect imports. The existing thirty-six
W13×13 paid rank positions, fifteen complete widths, old 13×21/22 widths,
and FB124/125/154 cuts are all inherited from the supplied latest root.
The remaining seven W13×13 rank positions still require separate proof. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def PostDPFAMinusF36OldGuide15And9597_2039 : Scope :=
  fun a b r => PostDPFAMinusF36OldGuide15_2039 a b r ∧
    ¬(a = 13 ∧ b = 13 ∧ r ∈ ([95,97] : List Nat))

theorem f36OldGuide15_latest_toPostFA2039 {a b r : Nat}
    (h : PostDPFAMinusF36OldGuide15_2039 a b r) :
    PostDPFA2039 a b r :=
  f36OldGuide15_toPostFA2039 h.1

theorem oldGuide15_actual9597_guardedCover2039
    (r : Nat) (hr : r ∈ ([95,97] : List Nat)) :
    ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with h | h
  · subst r
    exact FA1313Old9597Compatible2039.cover952039
  · subst r
    exact FA1313Old9597Compatible2039.cover972039

theorem box193_oldGuide15Trim9597_2039 :
    Box193 PostDPFAMinusF36OldGuide15_2039 ↔
      Box193 PostDPFAMinusF36OldGuide15And9597_2039 := by
  constructor
  · intro h a b r raw
    exact h a b r raw.1
  · intro h a b r raw w q mixed one either any
    by_cases e : a = 13 ∧ b = 13 ∧ r ∈ ([95,97] : List Nat)
    · obtain ⟨ha,hb,hr⟩ := e
      subst a
      subst b
      exact oldGuide15_actual9597_guardedCover2039 r hr
        ⟨f36OldGuide15_latest_toPostFA2039 raw,w,q,mixed,one,either,any⟩
    · exact h a b r ⟨raw,e⟩ w q mixed one either any

theorem finite1275_F38_FB154_oldGuide15_trim2039 :
    finite1275 ↔ Box193 PostDPFAMinusF36OldGuide15And9597_2039 ∧
      Box193 PostDPFBMinusRows1241251542039 :=
  finite1275_F36_FB154_oldGuide15_trim2039.trans
    (and_congr box193_oldGuide15Trim9597_2039 Iff.rfl)

theorem f38OldGuide15_toPostFA2039 {a b r : Nat}
    (h : PostDPFAMinusF36OldGuide15And9597_2039 a b r) :
    PostDPFA2039 a b r :=
  f36OldGuide15_latest_toPostFA2039 h.1

#print axioms f36OldGuide15_latest_toPostFA2039
#print axioms oldGuide15_actual9597_guardedCover2039
#print axioms box193_oldGuide15Trim9597_2039
#print axioms finite1275_F38_FB154_oldGuide15_trim2039
#print axioms f38OldGuide15_toPostFA2039
end RectangularH3.DotFiniteNarrow2039
