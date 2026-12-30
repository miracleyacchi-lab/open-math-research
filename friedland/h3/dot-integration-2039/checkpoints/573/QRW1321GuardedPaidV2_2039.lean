import QRW1321OrbitFamilyV2_2039
import QRNativeRosterGuardedOrbitBridgeV2_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.W1321Paid2039
open RectangularH3.DotFiniteCoverage2039 RectangularH3.PaperPencil FAHall2039
open RectangularH3.FAOriginalQR2039.W1321Family2039
noncomputable section
def rows : List QRNativeRosterKey2039 := [
  ⟨13,21,68,186,3,5⟩,⟨13,21,69,187,3,5⟩,⟨13,21,70,188,3,5⟩,
  ⟨13,21,73,190,3,5⟩,⟨13,21,74,191,3,5⟩]
theorem offers {B:Scope} (h:Pending2039) (z:QRNativeRosterKey2039) (hz:z∈rows) : QRNativeGuardedOrbitOffer2039 B z := by
  intro _ _
  have choices : z=⟨13,21,68,186,3,5⟩ ∨ z=⟨13,21,69,187,3,5⟩ ∨ z=⟨13,21,70,188,3,5⟩ ∨ z=⟨13,21,73,190,3,5⟩ ∨ z=⟨13,21,74,191,3,5⟩ := by
    simpa [rows] using hz
  rcases choices with e|e|e|e|e
  · subst z; exact orbit h ⟨1,by decide +kernel⟩ 68
  · subst z; exact orbit h ⟨2,by decide +kernel⟩ 69
  · subst z; exact orbit h ⟨3,by decide +kernel⟩ 70
  · subst z; exact orbit h ⟨5,by decide +kernel⟩ 73
  · subst z; exact orbit h ⟨6,by decide +kernel⟩ 74
theorem rowCover {B:Scope} (h:Pending2039) (z:QRNativeRosterKey2039) (hz:z∈rows) (ok:qrNativeKeyOK2039 z=true) : ExactGridRowCover2039 B (qrNativeKeyRankRow2039 z) :=
  qrNativeKeyCover_sound2039 z ok (qrNativeGuardedGeometry_of_orbit2039 z ok (offers h z hz))
theorem paid {B:Scope} (h:Pending2039) (checked:rows.all qrNativeKeyOK2039=true) (x:RankRow2039) (hit:qrNativeRosterHit2039 rows x.a x.b x.r=true) : ExactGridRowCover2039 B x :=
  qrNativeRosterPaid_of_orbits2039 rows checked (fun z hz=>offers h z hz) x hit
#print axioms offers
#print axioms rowCover
#print axioms paid
end
end RectangularH3.DotFiniteNarrow2039.W1321Paid2039
