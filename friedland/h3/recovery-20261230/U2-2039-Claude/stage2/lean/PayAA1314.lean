import MiddleAA1311
import WidthAA1312
import WidthAA1313
import RangesAA1314
namespace RectangularH3.SmallW.Raw
open MediumAA Reduction980
set_option Elab.async false
set_option maxHeartbeats 5500000
theorem whole1314 {a b c:ℕ} (st:Strict a b c)
    (hit:new1314 a b (deficit a b c) (deficit a b c-L a b)):
    GridSpan a b c (expected a b c):=by
  let d:=deficit a b c-L a b
  let E:=deficit a b c
  change new1314 a b E d at hit
  have pos:0<d:=by
    by_contra! bad
    have z:d=0:=by omega
    rw [z] at hit
    unfold new1314 at hit
    omega
  have eq:deficit a b c=L a b+d:=by unfold d at *;omega
  rcases hit with ⟨rfl,h,s,t⟩|⟨rfl,⟨h,s,t⟩|⟨h,l,t⟩|⟨h,l,t⟩⟩|⟨rfl,⟨l,t⟩|⟨h,l,t⟩⟩
  · exact below5 st eq s h t
  · exact below6 st eq s h t
  · rcases l with l|l|l
    · exact six71 st eq h (.inl l) t
    · exact six71 st eq h (.inr l) t
    exact sixMiddle st eq l h t
  · exact SharedBB.allSix st h eq (by unfold L;omega) (by unfold L;omega)
  · rcases l with l|l|⟨h,s⟩
    · exact seven37Full st eq (.inl l) t
    · exact seven37Full st eq (.inr l) t
    exact sevenMiddle st eq s h t
  exact SharedBB.allSevenExtra st h eq (by unfold L;omega) (by unfold L;omega)
#print axioms whole1314
end RectangularH3.SmallW.Raw
