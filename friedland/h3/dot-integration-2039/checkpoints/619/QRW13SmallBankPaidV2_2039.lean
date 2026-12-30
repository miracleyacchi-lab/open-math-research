import QRW13SmallBankFamilyV2_2039
import QRNativeRosterGuardedOrbitBridgeV2_2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039.W13SmallBankPaid2039
open RectangularH3.DotFiniteCoverage2039 RectangularH3.PaperPencil FAHall2039
open RectangularH3.FAOriginalQR2039.W13SmallBankFamily2039
noncomputable section
def firstRows : List QRNativeRosterKey2039 := [
  ⟨13,16,49,135,3,5⟩,⟨13,17,53,145,3,5⟩,⟨13,17,54,146,3,5⟩,⟨13,17,55,147,3,5⟩,
  ⟨13,18,56,155,3,5⟩,⟨13,18,59,157,3,5⟩,⟨13,18,60,158,3,5⟩,
  ⟨13,19,60,165,3,5⟩,⟨13,19,61,166,3,5⟩,⟨13,19,62,167,3,5⟩,⟨13,19,63,168,3,5⟩]
def middleRows : List QRNativeRosterKey2039 := [
  ⟨13,20,66,177,3,5⟩,⟨13,20,67,178,3,5⟩,⟨13,20,68,179,3,5⟩,
  ⟨13,21,68,186,3,5⟩,⟨13,21,69,187,3,5⟩,⟨13,21,70,188,3,5⟩,⟨13,21,73,190,3,5⟩,⟨13,21,74,191,3,5⟩,
  ⟨13,22,71,196,3,5⟩,⟨13,22,73,197,3,5⟩,⟨13,22,75,199,3,5⟩,⟨13,22,76,200,3,5⟩]
def lastRows : List QRNativeRosterKey2039 := [⟨13,22,78,201,3,5⟩,⟨13,22,79,202,3,5⟩]
def rows : List QRNativeRosterKey2039 := firstRows++middleRows++lastRows

theorem offers {B:Scope} (h:Pending2039) (z:QRNativeRosterKey2039) (hz:z∈rows) : QRNativeGuardedOrbitOffer2039 B z := by
  intro _ _
  simp [rows,firstRows,middleRows,lastRows,or_assoc] at hz
  rcases hz with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · subst z; exact orbit h ⟨0,1,by decide +kernel⟩ 49
  · subst z; exact orbit h ⟨0,2,by decide +kernel⟩ 53
  · subst z; exact orbit h ⟨1,1,by decide +kernel⟩ 54
  · subst z; exact orbit h ⟨2,0,by decide +kernel⟩ 55
  · subst z; exact orbit h ⟨0,3,by decide +kernel⟩ 56
  · subst z; exact orbit h ⟨2,1,by decide +kernel⟩ 59
  · subst z; exact orbit h ⟨3,0,by decide +kernel⟩ 60
  · subst z; exact orbit h ⟨0,4,by decide +kernel⟩ 60
  · subst z; exact orbit h ⟨1,3,by decide +kernel⟩ 61
  · subst z; exact orbit h ⟨2,2,by decide +kernel⟩ 62
  · subst z; exact orbit h ⟨3,1,by decide +kernel⟩ 63
  · subst z; exact orbit h ⟨2,3,by decide +kernel⟩ 66
  · subst z; exact orbit h ⟨3,2,by decide +kernel⟩ 67
  · subst z; exact orbit h ⟨4,1,by decide +kernel⟩ 68
  · subst z; exact orbit h ⟨1,5,by decide +kernel⟩ 68
  · subst z; exact orbit h ⟨2,4,by decide +kernel⟩ 69
  · subst z; exact orbit h ⟨3,3,by decide +kernel⟩ 70
  · subst z; exact orbit h ⟨5,1,by decide +kernel⟩ 73
  · subst z; exact orbit h ⟨6,0,by decide +kernel⟩ 74
  · subst z; exact orbit h ⟨1,6,by decide +kernel⟩ 71
  · subst z; exact orbit h ⟨2,5,by decide +kernel⟩ 73
  · subst z; exact orbit h ⟨4,3,by decide +kernel⟩ 75
  · subst z; exact orbit h ⟨5,2,by decide +kernel⟩ 76
  · subst z; exact orbit h ⟨6,1,by decide +kernel⟩ 78
  · subst z; exact orbit h ⟨7,0,by decide +kernel⟩ 79

theorem rowCover {B:Scope} (h:Pending2039) (z:QRNativeRosterKey2039) (hz:z∈rows) (ok:qrNativeKeyOK2039 z=true) : ExactGridRowCover2039 B (qrNativeKeyRankRow2039 z) :=
  qrNativeKeyCover_sound2039 z ok (qrNativeGuardedGeometry_of_orbit2039 z ok (offers h z hz))
theorem paid {B:Scope} (h:Pending2039) (checked:rows.all qrNativeKeyOK2039=true) (x:RankRow2039) (hit:qrNativeRosterHit2039 rows x.a x.b x.r=true) : ExactGridRowCover2039 B x :=
  qrNativeRosterPaid_of_orbits2039 rows checked (fun z hz=>offers h z hz) x hit
#print axioms offers
#print axioms rowCover
#print axioms paid
end
end RectangularH3.DotFiniteNarrow2039.W13SmallBankPaid2039
