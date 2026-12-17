import PaperOrder126
import MiddleResidualShape28

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- Every legacy global field supplies its narrower paper-row endpoint. -/
theorem paperRows_of_legacy127 {P : Scope} (h : PaperWithoutNarrowMiddle28) :
    PaperRows P := by
  constructor
  · intro a b c hn he
    exact grid_of_complex (h.early hn.strict he)
  · intro a b c hn ha _
    exact grid_of_complex (h.firstAxes hn.strict ha)
  · intro a b c hn _ _ he
    exact grid_of_complex (h.smallDeficit hn.strict he)
  · intro a b c hn ha
    exact grid_of_complex (h.largeFirst hn.strict ha)
  · intro a b c hn ha hb
    exact grid_of_complex (h.smallWide hn.strict hn.row ha hb)
  · intro a b c hn ha hu hb
    exact grid_of_complex (h.outer hn.strict ha hu hb)
  · intro a b c hn ha hu hb1 hb2 hc
    exact grid_of_complex (h.braid hn.strict ha hu hb1 hb2 hn.gap hc)
  · intro a b c hn ha hu hb _ hc
    exact grid_of_complex (h.projective hn.strict ha hu hb hc)
  · intro a b c hn ha hu hb hc
    exact grid_of_complex (h.centered hn.strict ha hu hb hn.gap hc)
  · intro a b c hn ha hu hb hc
    exact grid_of_complex (h.upper47 hn.strict ha hu hb hc)

/-- The historical wrapper can directly consume the legacy fields. The
parameter is matched by official_iff_without_narrow_middle28 when the
archived import closure is available. No new H3 theorem here. -/
theorem literal_of_legacy_wrapper127
    (checkedWrapper : H3Exact ↔ PaperWithoutNarrowMiddle28)
    (r : PaperWithoutNarrowMiddle28) : Reference.H3 := by
  rw [Reference.strict_literal]
  exact checkedWrapper.mpr r

theorem legacy_iff_paperRows127 (m : Middle)
    (old : H3Exact ↔ PaperWithoutNarrowMiddle28) :
    PaperWithoutNarrowMiddle28 ↔ PaperRows full := by
  have h := literal_h3_iff_paperRows m
  rw [Reference.strict_literal] at h
  exact old.symm.trans h

#print axioms paperRows_of_legacy127
#print axioms literal_of_legacy_wrapper127
#print axioms legacy_iff_paperRows127
end RectangularH3.Backwards107
