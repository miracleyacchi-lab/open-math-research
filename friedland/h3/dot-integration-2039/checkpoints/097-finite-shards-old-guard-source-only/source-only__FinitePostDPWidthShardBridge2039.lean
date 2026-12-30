import FinitePostDPWidthShardData2039
import FinitePostDPExecutableBridge2039

/-! SOURCE-ONLY exact consumer of local kernel-checked shard certificates.
    Missing width or rank coverage stays a real hypothesis. No automatic
    finite closure and no claimed true survivor count. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Width metadata alone handles the finite a,b rectangle. The individual
    shard fields carry checked local arithmetic, while actual old/paid
    soundness and keep necessity are supplied independently. -/
theorem finite1275_of_checkedWidthShards2039
    (keepA keepB oldA oldB paidA paidB : RankRow2039 → Bool)
    (wa wb : ExecutableDPWitness2039) (PA PB : Scope)
    (soundA : valid1160 PA) (soundB : valid1160 PB)
    (necessaryA : ∀ {a b r : Nat}, PostDPFA2039 a b r → literalFiniteWindow0031 a b r → keepA ⟨a,b,r⟩=true)
    (necessaryB : ∀ {a b r : Nat}, PostDPFB2039 a b r → literalFiniteWindow0031 a b r → keepB ⟨a,b,r⟩=true)
    (oldSoundA : ∀ x, oldA x=true → ¬ExactRowGuard2039 PostDPFA2039 x)
    (oldSoundB : ∀ x, oldB x=true → ¬ExactRowGuard2039 PostDPFB2039 x)
    (paidSoundA : ∀ x, paidA x=true → PA x.a x.b (smallRankHigh0225 x.a x.b x.r))
    (paidSoundB : ∀ x, paidB x=true → PB x.a x.b (smallRankHigh0225 x.a x.b x.r))
    (sa : List (WidthShard2039 keepA oldA paidA wa 931))
    (sb : List (WidthShard2039 keepB oldB paidB wb 5556))
    (ca : widthMetadataCheck2039 sa 13 24 (fun _=>64)=true)
    (cb : widthMetadataCheck2039 sb 25 47 (fun a=>min 187 (4*a-1))=true) : finite1275 := by
  refine finite1275_of_executableSlices2039 keepA keepB wa wb PA PB soundA soundB necessaryA necessaryB ?_ ?_
  · intro a b ha na ab hb x hx
    obtain ⟨s,_,hs⟩ := widthMetadataCheck_sound2039 ca ha na ab hb
    have cert := widthShard_slice2039 s hs
    exact executableSliceCover_of_partition2039 keepA wa oldA paidA oldSoundA paidSoundA cert x hx
  · intro a b ha na ab ratio hb x hx
    have bound : b≤min 187 (4*a-1) := Nat.le_min.mpr ⟨hb,by omega⟩
    obtain ⟨s,_,hs⟩ := widthMetadataCheck_sound2039 cb ha na ab bound
    have cert := widthShard_slice2039 s hs
    exact executableSliceCover_of_partition2039 keepB wb oldB paidB oldSoundB paidSoundB cert x hx

#print axioms widthShard_slice2039
#print axioms widthMetadataCheck_sound2039
#print axioms finite1275_of_checkedWidthShards2039
end RectangularH3.DotFiniteNarrow2039
