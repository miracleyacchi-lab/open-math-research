import FA13211322FB124125FinalTrim2039
import FinitePostDPRankBandProof2039

/-! SOURCE ONLY. Exact partial FA row trim from the current actual F root
(13×21 and 13×22 already removed; FB rows 124/125 unchanged).
No new old-check computation, no new geometry, and no full-width claim.
The only new explicit hypothesis is actual guarded cover of each named rank. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def PostDPFAMinus13211322And1313Rows2039 (rows : List Nat) : Scope :=
  fun a b r => PostDPFAMinus132113222039 a b r ∧ ¬(a=13 ∧ b=13 ∧ r ∈ rows)

def w1313PartialBandMetadata2039 (rows : List Nat)
    (bands : List (RankBandProof2039 PostDPFA2039 13 13)) : Bool :=
  rows.all fun r => bands.any fun s => decide (s.lo≤r ∧ r≤s.hi)

theorem w1313PartialCover_of_metadata2039 {rows : List Nat}
    (bands : List (RankBandProof2039 PostDPFA2039 13 13))
    (cert : w1313PartialBandMetadata2039 rows bands=true) :
    ∀ r, r ∈ rows → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩ := by
  intro r hr
  unfold w1313PartialBandMetadata2039 at cert
  have hit := List.all_eq_true.mp cert r hr
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp hit
  have bounds := of_decide_eq_true hs
  exact s.cover r bounds.1 bounds.2

theorem FA_postDP_width13211322_1313rows_trimFromCovers2039
    (rows : List Nat)
    (covers : ∀ r, r ∈ rows → ExactGridRowCover2039 PostDPFA2039 ⟨13,13,r⟩) :
    Box193 PostDPFAMinus132113222039 ↔
    Box193 (PostDPFAMinus13211322And1313Rows2039 rows) := by
  constructor
  · intro h a b r p
    exact h a b r p.1
  · intro h a b r p w q mixed one either any
    by_cases e : a=13 ∧ b=13 ∧ r ∈ rows
    · obtain ⟨ha,hb,hr⟩ := e
      subst a
      subst b
      exact covers r hr ⟨p.1.1,w,q,mixed,one,either,any⟩
    · exact h a b r ⟨p,e⟩ w q mixed one either any

theorem finite1275_postDP_rows124125_width13211322_1313rows_trimFromBands2039
    (rows : List Nat)
    (bands : List (RankBandProof2039 PostDPFA2039 13 13))
    (cert : w1313PartialBandMetadata2039 rows bands=true) :
    finite1275 ↔ Box193 (PostDPFAMinus13211322And1313Rows2039 rows) ∧
      Box193 PostDPFBMinusRows1241252039 :=
  finite1275_postDP_rows124125_width13211322_trim2039.trans
    (and_congr (FA_postDP_width13211322_1313rows_trimFromCovers2039 rows
      (w1313PartialCover_of_metadata2039 bands cert)) Iff.rfl)

#print axioms PostDPFAMinus13211322And1313Rows2039
#print axioms w1313PartialBandMetadata2039
#print axioms w1313PartialCover_of_metadata2039
#print axioms FA_postDP_width13211322_1313rows_trimFromCovers2039
#print axioms finite1275_postDP_rows124125_width13211322_1313rows_trimFromBands2039
end RectangularH3.DotFiniteNarrow2039
