import ResearchVerification.Friedland.SquareH2.SatelliteCrossProfiles
import ResearchVerification.Friedland.SatelliteCrossData0
import ResearchVerification.Friedland.SatelliteCrossData1
import ResearchVerification.Friedland.SatelliteCrossData2
import ResearchVerification.Friedland.SatelliteCrossData3

/-! Exact finite lookup of all twenty-two ordinary cross profiles in
the original uniform satellite proof. The rank of every prefix is
taken from the same original data, not a new choice at each prefix. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossLibrary

open SatelliteCrossCertificates

theorem verified (i : Fin 22) :
    ∃ d : Data (profile i).b (profile i).c (profile i).r (profile i).s (profile i).e,
      respects (profile i).kr (profile i).ks d ∧ FullBasis d := by
  fin_cases i
  · exact SatelliteCrossCertificates.tile0
  · exact SatelliteCrossCertificates.tile1
  · exact SatelliteCrossCertificates.tile2
  · exact SatelliteCrossCertificates.tile3
  · exact SatelliteCrossCertificates.tile4
  · exact SatelliteCrossCertificates.tile5
  · exact SatelliteCrossCertificates.tile6
  · exact SatelliteCrossCertificates.tile7
  · exact SatelliteCrossCertificates.tile8
  · exact SatelliteCrossCertificates.tile9
  · exact SatelliteCrossCertificates.tile10
  · exact SatelliteCrossCertificates.tile11
  · exact SatelliteCrossCertificates.tile12
  · exact SatelliteCrossCertificates.tile13
  · exact SatelliteCrossCertificates.tile14
  · exact SatelliteCrossCertificates.tile15
  · exact SatelliteCrossCertificates.tile16
  · exact SatelliteCrossCertificates.tile17
  · exact SatelliteCrossCertificates.tile18
  · exact SatelliteCrossCertificates.tile19
  · exact SatelliteCrossCertificates.tile20
  · exact SatelliteCrossCertificates.tile21

/-- All earlier external prefixes retain exactly their actual columns,
with the rank given by the exact original profile. -/
theorem all_prefixes (i : Fin 22) :
    ∃ d : Data (profile i).b (profile i).c (profile i).r (profile i).s (profile i).e,
      respects (profile i).kr (profile i).ks d ∧ ∀ l ≤ (profile i).e,
        ((matrix (prefixData d l)).map (Int.castRingHom ℂ)).rank=
          (profile i).r*(profile i).c+(profile i).s*(profile i).b+3*l := by
  obtain ⟨d,hs,hbasis⟩ := verified i
  refine ⟨d,hs,?_⟩
  intro l hl
  exact prefix_rank d hbasis hl

#print axioms verified
#print axioms all_prefixes

end ResearchVerification.Friedland.SquareH2.SatelliteCrossLibrary
