import QRNativeRosterArithmetic2039
import FiniteQRNativeSummedSamePeakV8_2039
import FinitePostDPDirectGridShards2039

/- SOURCE ONLY. Connect the accepted scalar consumer to the exact original
   Box193 row guard. No Boolean is interpreted as actual residual membership;
   all seven antecedents and literal 0031 window are retained verbatim from
   the kernel-checked ExactRowGuard2039. Genuine same-profile geometry remains
   an explicit required producer. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039 FAHall2039
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

def qrNativeKeyRankRow2039 (z : QRNativeRosterKey2039) : RankRow2039 := ⟨z.a,z.b,z.r⟩

/-- Genuine row geometry is required at the SAME profile and exact literal
    rank. It will be produced by the original physical orbit route, not by
    the numeric table. -/
def QRNativeGuardedGeometry2039 (B : Scope) (z : QRNativeRosterKey2039) : Prop :=
  ExactRowGuard2039 B (qrNativeKeyRankRow2039 z) →
    ¬GridSpan z.a z.b z.c z.r → QRNativeSummedSamePeakOutput2039 z.a z.b z.c z.r z.t z.k

theorem qrNativeKeyCover_sound2039 {B : Scope} (z : QRNativeRosterKey2039)
    (ok : qrNativeKeyOK2039 z=true)
    (geometry : QRNativeGuardedGeometry2039 B z) :
    ExactGridRowCover2039 B (qrNativeKeyRankRow2039 z) := by
  obtain ⟨bounds,minimal,scan⟩:=qrNativeKeyOK_sound2039 ok
  rcases bounds with ⟨ha13,_ha24,ab,_hb64,hr,_cap,rb,cr,ar,br,_area,_high,hcn,_low,
    ht,ta,tb,tr,tg,_tk,_ka,_kb,_len,width,mass,rL,room,Er,budget,E0,edge⟩
  have ceq:z.c=smallRankHigh0225 z.a z.b z.r:=
    (show z.c=rankHighNumeric2039 z.a z.b z.r from hcn).trans
      (rankHighNumeric_eq2039 z.a z.b z.r)
  intro guard
  have win:=guard.2.1
  obtain ⟨ha0,ab0,hr0,rb0,interval,_,_,_⟩:=win
  have top:expected z.a z.b z.c=z.r:=by
    rw [ceq]
    exact (direct_rank_top_window0711 ha0 ab0 hr0 rb0 interval).2
  change GridSpan z.a z.b (smallRankHigh0225 z.a z.b z.r) z.r
  rw [←ceq]
  by_contra bad
  exact reject_qr_native_summed_same_peak2039 (by omega :7≤z.a) ab hr rb cr ar br
    ht ta tb tr tg width mass minimal rL room Er budget E0 top.symm edge bad scan
    (geometry guard bad)

/-- Exact finite paid soundness in the existing direct row-cover API.
    The numeric check can be performed in chunks independently; geometry
    is a separate theorem at every included key and cannot be manufactured
    by the candidate roster. Missing hits never imply negative membership. -/
theorem qrNativeRosterCover_sound2039 {B : Scope} (rows : List QRNativeRosterKey2039)
    (checked : rows.all qrNativeKeyOK2039=true)
    (geometry : ∀z∈rows, QRNativeGuardedGeometry2039 B z)
    (x : RankRow2039) (hit : qrNativeRosterHit2039 rows x.a x.b x.r=true) :
    ExactGridRowCover2039 B x := by
  obtain ⟨z,hz,ha,hb,hr,ok⟩:=qrNativeRosterHit_witness2039 checked hit
  have eq:qrNativeKeyRankRow2039 z=x:=by
    cases x
    simp [qrNativeKeyRankRow2039,ha,hb,hr]
  exact eq ▸ qrNativeKeyCover_sound2039 z ok (geometry z hz)

#print axioms qrNativeKeyCover_sound2039
#print axioms qrNativeRosterCover_sound2039
end RectangularH3.DotFiniteNarrow2039
