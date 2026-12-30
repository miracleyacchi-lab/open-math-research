import QRNativeRosterGuardBridge2039
import QRActualNativeGridOfOrbitV7_2039

/- SOURCE ONLY; actual final native orbit module is still pending B2 and
   arm/cycle split. This bridge needs only the genuine original physical
   orbit at each exact row, rather than any synthetic rank matrix or a
   stronger global valid1160 predicate. All seven actual row guards and
   the literal 0031 rank window are retained. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
noncomputable local instance (a b r : ℕ) : Fintype (RectangularH3.SharedSpine.MarkPairArm a b r) :=
  instFintypeMarkPairArm_sharp699 a b r
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039 RectangularH3.PaperPencil FAHall2039
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def QRNativeGuardedOrbitOffer2039 (B : Scope) (z : QRNativeRosterKey2039) : Prop :=
  ExactRowGuard2039 B (qrNativeKeyRankRow2039 z) → ¬GridSpan z.a z.b z.c z.r →
    ∃ (mark : Fin z.k ↪ Fin z.r), QROriginalOrbitSeed2039 (a:=z.a) (b:=z.b) (c:=z.c)
      (R:=Fin (z.a-z.k)) (B:=Fin (z.b-z.k)) mark

/-- Only the true original all-q physical offer remains as geometric input.
    The accepted arithmetic profile checker supplies literal numeric gates;
    the original finite window supplies the literal expected rank. -/
theorem qrNativeGuardedGeometry_of_orbit2039 {B : Scope} (z : QRNativeRosterKey2039)
    (ok : qrNativeKeyOK2039 z=true)
    (producer : QRNativeGuardedOrbitOffer2039 B z) : QRNativeGuardedGeometry2039 B z := by
  obtain ⟨bounds,minimal,_scan⟩:=qrNativeKeyOK_sound2039 ok
  rcases bounds with ⟨ha13,_ha24,ab,_hb64,hr,_cap,rb,cr,_ar,br,_area,_high,hcn,_low,
    ht,ta,tb,tr,_tg,tk,ka,kb,len,_width,mass,rL,room,Er,budget,E0,edge⟩
  intro guard bad
  have ceq:z.c=smallRankHigh0225 z.a z.b z.r:=
    (show z.c=rankHighNumeric2039 z.a z.b z.r from hcn).trans
      (rankHighNumeric_eq2039 z.a z.b z.r)
  have win:=guard.2.1
  obtain ⟨ha0,ab0,hr0,rb0,interval,_,_,_⟩:=win
  have top:expected z.a z.b z.c=z.r:=by
    rw [ceq]
    exact (direct_rank_top_window0711 ha0 ab0 hr0 rb0 interval).2
  obtain ⟨mark,offer⟩:=producer guard bad
  exact qrNativeSummedRecordOfOrbit2039 (by omega :7≤z.a) ab hr rb cr br ht ta tb tr tk ka kb len
    mass minimal rL room Er budget E0 top.symm edge bad mark offer

/-- Existing exact paidSound row API, now with only literal arithmetic and
    genuine original orbit offer requirements. Works on any checked local
    subset; no assertion that the 596 candidate rows exhaust the guard. -/
theorem qrNativeRosterPaid_of_orbits2039 {B : Scope} (rows : List QRNativeRosterKey2039)
    (checked : rows.all qrNativeKeyOK2039=true)
    (geometry : ∀z∈rows, QRNativeGuardedOrbitOffer2039 B z)
    (x : RankRow2039) (hit : qrNativeRosterHit2039 rows x.a x.b x.r=true) :
    ExactGridRowCover2039 B x :=
  qrNativeRosterCover_sound2039 rows checked
    (fun z hz=>qrNativeGuardedGeometry_of_orbit2039 z (List.all_eq_true.mp checked z hz) (geometry z hz)) x hit

#print axioms qrNativeGuardedGeometry_of_orbit2039
#print axioms qrNativeRosterPaid_of_orbits2039
end RectangularH3.DotFiniteNarrow2039
