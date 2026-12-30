import QRActualNativeProfileTransportV2_2039
import FiniteStrong49FromPeak2039V5
import FBStrong50FullRosterSelectedV7_2039
import FiniteV4ThreeScalar2039

/-! Source-only final physical interface: the true flexible all-q row offer
    produces the original B2 peak ONCE; both high inequalities and the low
    cycle use the SAME mu,p0,w,p,mx,cap,peak,fix,ub,att at that failed grid.
    The accepted scalar endpoints and literal three last3 rows are reused.
    No independently chosen peak, stronger common-dx bank, or scope swap.
    Actual all-q row offers for each of the three rows remain indispensable. -/
open RectangularH3
namespace RectangularH3.DotFiniteNarrow2039

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- The exact flexible six-mark offer, using the original expected rank. -/
def V4OrbitOffer2039 (a b c : ℕ) : Prop :=
  ∃ mark : Fin 6 ↪ Fin (expected a b c),
    PaperPencil.QROriginalOrbitSeed2039 (a:=a) (b:=b) (c:=c)
      (R:=Fin (a-6)) (B:=Fin (b-6)) mark

theorem v4_geometry_of_orbit2039 {a b c : ℕ}
    (ha : 7≤a) (ab : a≤b) (edge : L a b+5≤c)
    (big : 2*L a b≤deficit a b c)
    (len : 2*6-3+5≤L a b)
    (room : deficit a b c+7≤expected a b c)
    (pay : Upper.Ridge.pay700 (L a b) (deficit a b c) c 5)
    (bank : V4OrbitOffer2039 a b c) : V4Geometry2039 a b c := by
  classical
  unfold V4Geometry2039
  intro bad
  obtain ⟨mark,offer⟩ := bank
  have ll : L a b+2=a+b := by unfold L;omega
  have lo : L a b<c := by omega
  have eq : expected a b c+deficit a b c=a*b := by unfold deficit at *;omega
  have price : c*deficit a b c≤expected a b c*L a b :=
    (Reduction980.volume (a:=a) (b:=b) (c:=c) (by omega) ab (by omega)).2.1
  have cr : c≤expected a b c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<L a b by omega)
    exact (Nat.mul_le_mul_left c (by omega : L a b≤deficit a b c)).trans price
  have hr : 0<expected a b c := by omega
  have rb : expected a b c≤a*b := by omega
  have E0 : 0<a*b-expected a b c := by unfold deficit at *;omega
  have ar : a≤expected a b c := by omega
  have br : b≤expected a b c := by omega
  have ka : 6≤a := by omega
  have kb : 6≤b := ka.trans ab
  have base : a+b-2≤a*b-expected a b c := by unfold deficit at big;omega
  have mass := pay.1
  change deficit a b c≤6*(L a b-6+1) at mass
  obtain ⟨mu,p0,w,p,mx,cap,peak,pc,wp,pe,fix,ub,att⟩ :=
    PaperPencil.qrNativeProfileOfOrbit2039 hr rb cr E0 (by decide:0<6) bad mark offer
  refine ⟨w,p,wp,pe,?_,?_⟩
  · intro high
    obtain ⟨wl,s49⟩ := PaperPencil.fb_strong49_samePeak_withoutOffer2039
      (τ:=6) (h:=5) hr rb cr ar br (by decide) ka kb le_rfl (by omega)
      ka kb base (by simpa only [L,deficit] using mass) (by omega) room
      bad mx pc wp pe fix cap peak ub att (by omega) price E0 rfl ha ab edge high
    have s50 := PaperPencil.fbStrong50FullRoster2039 (h:=5)
      hr rb cr br ka kb bad mx pc wp pe fix cap peak ub att E0 rfl ha ab edge high wl mark offer
    exact ⟨wl.le,s49,s50⟩
  · intro low
    exact PaperPencil.fbFlexibleCycle704_2039 (h:=5) hr rb cr br ka kb bad
      mx pc wp pe fix cap peak ub att E0 rfl ha ab edge low len mark offer

/-- The three pending ORIGINAL V.4 table rows. These require a genuine
    flexible all-q row offer in each shape, not simply local pair ranks.
    The accepted scalar arithmetic is not repeated. -/
theorem v4_grid_25_125_of_orbit2039 (offer : V4OrbitOffer2039 25 25 125) :
    GridSpan 25 25 125 452 :=
  v4_grid_25_125_2039 (v4_geometry_of_orbit2039
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    v4_scalar_25_125_2039.1 offer)

theorem v4_grid_25_124_of_orbit2039 (offer : V4OrbitOffer2039 25 25 124) :
    GridSpan 25 25 124 451 :=
  v4_grid_25_124_2039 (v4_geometry_of_orbit2039
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    v4_scalar_25_124_2039.1 offer)

theorem v4_grid_27_154_of_orbit2039 (offer : V4OrbitOffer2039 27 27 154) :
    GridSpan 27 27 154 545 :=
  v4_grid_27_154_2039 (v4_geometry_of_orbit2039
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    v4_scalar_27_154_2039.1 offer)

#print axioms v4_geometry_of_orbit2039
#print axioms v4_grid_25_125_of_orbit2039
#print axioms v4_grid_25_124_of_orbit2039
#print axioms v4_grid_27_154_of_orbit2039
end RectangularH3.DotFiniteNarrow2039
