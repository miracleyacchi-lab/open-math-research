import FinitePostDPWidthShardData2039
import FinitePostDPExecutableBridge2039

/-! SOURCE-ONLY direct exact row-geometry dispatcher. A row-specific new
    physical theorem need not be strengthened to a globally sound valid1160
    predicate; the actual Box193 goal is GridSpan at the literal rank.
    Keep and old positives require exact soundness, and all local shard
    coverage fields remain hypotheses. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def ExactGridRowCover2039 (B : Scope) (x : RankRow2039) : Prop :=
  ExactRowGuard2039 B x → GridSpan x.a x.b (smallRankHigh0225 x.a x.b x.r) x.r

/-- A complex row-specific SpanAt theorem at the original literal high
    endpoint gives the actual required rank, using the original window. -/
theorem exactGridRow_of_span2039 {B : Scope} {x : RankRow2039}
    (h : ExactRowGuard2039 B x → SpanAt x.a x.b (smallRankHigh0225 x.a x.b x.r)) :
    ExactGridRowCover2039 B x := by
  intro guard
  have w := guard.2.1
  obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
  have eq := (direct_rank_top_window0711 ha ab hr rb interval).2
  have grid := grid_of_complex (h guard)
  rw [eq] at grid
  exact grid

/-- Positive branch may prove the exact grid under the guard rather than
    over all c/r. Negative branch must prove contradiction from the guard. -/
theorem executableSliceGrid_of_partition2039 {B : Scope}
    (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (oldCheck paidCheck : RankRow2039 → Bool) {rCap a b : Nat}
    (oldSound : ∀ x, oldCheck x=true → ¬ExactRowGuard2039 B x)
    (paidSound : ∀ x, paidCheck x=true → ExactGridRowCover2039 B x)
    (cert : (executableResidualSlice2039 keep wit rCap a b).all
      (fun x=>oldCheck x || paidCheck x)=true) :
    ∀ x ∈ executableResidualSlice2039 keep wit rCap a b, ExactGridRowCover2039 B x := by
  refine all_slice_rows2039 (P:=ExactGridRowCover2039 B) (rCap:=rCap) (a:=a) (b:=b)
    (fun x=>oldCheck x || paidCheck x) keep wit ?_ cert
  intro x h
  rcases (Bool.or_eq_true _ _).mp h with h|h
  · exact fun guard => (oldSound x h guard).elim
  · exact paidSound x h

theorem box193A_of_executableGridSlices2039 (keep : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039)
    (necessary : ∀ {a b r : Nat}, PostDPFA2039 a b r → literalFiniteWindow0031 a b r → keep ⟨a,b,r⟩=true)
    (cover : ∀ a b : Nat, 13≤a → a≤24 → a≤b → b≤64 →
      ∀ x ∈ executableResidualSlice2039 keep wit 931 a b, ExactGridRowCover2039 PostDPFA2039 x) :
    Box193 PostDPFA2039 := by
  intro a b r p w q mixed one either any
  obtain ⟨ha,na,hb,_⟩ := fa_width2039 p.1
  exact cover a b ha na w.2.1 hb ⟨a,b,r⟩ (mem_executableSliceA2039 keep wit p w (necessary p w))
    ⟨p,w,q,mixed,one,either,any⟩

theorem box193B_of_executableGridSlices2039 (keep : RankRow2039 → Bool)
    (wit : ExecutableDPWitness2039)
    (necessary : ∀ {a b r : Nat}, PostDPFB2039 a b r → literalFiniteWindow0031 a b r → keep ⟨a,b,r⟩=true)
    (cover : ∀ a b : Nat, 25≤a → a≤47 → a≤b → b<4*a → b≤187 →
      ∀ x ∈ executableResidualSlice2039 keep wit 5556 a b, ExactGridRowCover2039 PostDPFB2039 x) :
    Box193 PostDPFB2039 := by
  intro a b r p w q mixed one either any
  obtain ⟨ha,na,ratio,hb,_⟩ := fb_width_postDP2039 p
  exact cover a b ha na w.2.1 ratio hb ⟨a,b,r⟩ (mem_executableSliceB2039 keep wit p w (necessary p w))
    ⟨p,w,q,mixed,one,either,any⟩

/-- Direct original finite closure conditional on actual local arithmetic
    certificates AND row geometry. No global paid-validity hypothesis needed
    if every positive certificate already supplies exact guarded GridSpan. -/
theorem finite1275_of_checkedGridWidthShards2039
    (keepA keepB oldA oldB paidA paidB : RankRow2039 → Bool)
    (wa wb : ExecutableDPWitness2039)
    (necessaryA : ∀ {a b r : Nat}, PostDPFA2039 a b r → literalFiniteWindow0031 a b r → keepA ⟨a,b,r⟩=true)
    (necessaryB : ∀ {a b r : Nat}, PostDPFB2039 a b r → literalFiniteWindow0031 a b r → keepB ⟨a,b,r⟩=true)
    (oldSoundA : ∀ x, oldA x=true → ¬ExactRowGuard2039 PostDPFA2039 x)
    (oldSoundB : ∀ x, oldB x=true → ¬ExactRowGuard2039 PostDPFB2039 x)
    (paidSoundA : ∀ x, paidA x=true → ExactGridRowCover2039 PostDPFA2039 x)
    (paidSoundB : ∀ x, paidB x=true → ExactGridRowCover2039 PostDPFB2039 x)
    (sa : List (WidthShard2039 keepA oldA paidA wa 931))
    (sb : List (WidthShard2039 keepB oldB paidB wb 5556))
    (ca : widthMetadataCheck2039 sa 13 24 (fun _=>64)=true)
    (cb : widthMetadataCheck2039 sb 25 47 (fun a=>min 187 (4*a-1))=true) : finite1275 := by
  apply trimFinite1275_BothDP29.mpr
  refine ⟨box193A_of_executableGridSlices2039 keepA wa necessaryA ?_,
    box193B_of_executableGridSlices2039 keepB wb necessaryB ?_⟩
  · intro a b ha na ab hb x hx
    obtain ⟨s,_,hs⟩ := widthMetadataCheck_sound2039 ca ha na ab hb
    have cert := widthShard_slice2039 s hs
    exact executableSliceGrid_of_partition2039 keepA wa oldA paidA oldSoundA paidSoundA cert x hx
  · intro a b ha na ab ratio hb x hx
    have bound : b≤min 187 (4*a-1) := Nat.le_min.mpr ⟨hb,by omega⟩
    obtain ⟨s,_,hs⟩ := widthMetadataCheck_sound2039 cb ha na ab bound
    have cert := widthShard_slice2039 s hs
    exact executableSliceGrid_of_partition2039 keepB wb oldB paidB oldSoundB paidSoundB cert x hx

#print axioms exactGridRow_of_span2039
#print axioms executableSliceGrid_of_partition2039
#print axioms box193A_of_executableGridSlices2039
#print axioms box193B_of_executableGridSlices2039
#print axioms finite1275_of_checkedGridWidthShards2039
end RectangularH3.DotFiniteNarrow2039
