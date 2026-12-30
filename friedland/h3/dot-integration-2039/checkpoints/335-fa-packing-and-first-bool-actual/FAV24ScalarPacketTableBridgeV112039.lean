import FAV24ScalarPacketTableV22039
import FAV24RawOwnerDataV112039

namespace RectangularH3.FA2039S
namespace ScalarPacketTable2039
noncomputable section
namespace OwnerData
variable {a b r : ℕ} (D : OwnerData a b r)

/-- Same integer data, not a new owner/group label choice. -/
def toRaw : RawOwnerData2039 a b r where
  M:=D.M
  d:=D.d
  ng:=D.ng
  k:=D.k
  q:=D.q
  sendA:=D.sendA
  sendB:=D.sendB
  bits:=D.bits

theorem toRawOwner (h : D.ownerOK) : D.toRaw.ownerOK := h

theorem toRawPrev (h : D.ownerOK) (g : Fin a) :
    (D.toRaw.toPlan (D.toRawOwner h)).prev g=prev g :=
  (prev_reverse (by have ha:=h.1;omega) g).symm

theorem toRawSeats (c : ℕ) (maxArm : Fin a→ℕ) (h : D.ownerOK)
    (seat : D.seatsOK c maxArm) :
    (D.toRaw.toPlan (D.toRawOwner h)).numericOK c maxArm := by
  intro g
  have he := D.toRawPrev h g
  simpa only [RawOwnerPlan2039.ell,he] using seat g

end OwnerData

/-- The exact source-only final bridge: a separately checked compact
arithmetic row now yields original GridSpan using the one full ordinary
physical proof, after that proof and this bridge pass actual strict/K.
The same scalar Row.valid definition may be checked in an environment
that imports absolutely no physical geometry. -/
theorem grid_of_scalar_row (T : Array Donor) (F : Row) (ok : F.valid T) :
    GridSpan F.a F.b F.c F.r := by
  obtain ⟨_,_,_,owner,seat⟩ := ok
  let D := F.raw T
  exact D.toRaw.grid_of_raw_data F.c (fun g=>F.maxArm[g.val]!) (D.toRawOwner owner)
    (D.toRawSeats F.c _ owner seat)

end
#print axioms OwnerData.toRawPrev
#print axioms OwnerData.toRawSeats
#print axioms grid_of_scalar_row
end ScalarPacketTable2039
end RectangularH3.FA2039S
