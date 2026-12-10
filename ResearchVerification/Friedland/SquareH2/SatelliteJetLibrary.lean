import ResearchVerification.Friedland.SatelliteJetDataTile000
import ResearchVerification.Friedland.SatelliteJetDataTile001
import ResearchVerification.Friedland.SatelliteJetDataTile002
import ResearchVerification.Friedland.SatelliteJetDataPilot
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile004Packed
import ResearchVerification.Friedland.SatelliteJetDataTile005
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile006Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile007Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile008Compact
import ResearchVerification.Friedland.SatelliteJetDataTile009
import ResearchVerification.Friedland.SatelliteJetDataTile010
import ResearchVerification.Friedland.SatelliteJetDataTile011
import ResearchVerification.Friedland.SatelliteJetDataTile012
import ResearchVerification.Friedland.SatelliteJetDataTile013
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile014Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile015Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile016Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile017Compact
import ResearchVerification.Friedland.SatelliteJetDataTile018
import ResearchVerification.Friedland.SatelliteJetDataTile019
import ResearchVerification.Friedland.SatelliteJetDataTile020
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile021Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile022Packed
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile023Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile024Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile025Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile026Compact
import ResearchVerification.Friedland.SatelliteJetDataTile027
import ResearchVerification.Friedland.SatelliteJetDataTile028
import ResearchVerification.Friedland.SatelliteJetDataTile029
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile030Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile031Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile032Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile033Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile034Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile035Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile036Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile037Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile038Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetDataTile039Compact
import ResearchVerification.Friedland.SquareH2.SatelliteJetProfiles

/-! Complete finite index interface for the forty fixed jet templates
in the original uniform overmarked proof. Each case uses its actual
certificate, not an independent choice of factors for each prefix. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteJetLibrary

open SatelliteJetTemplates SatelliteJetPrefixApplication

/-- Closed lookup of all forty original finite statements. -/
theorem verified (i : Fin 40) :
    ∃ d : Data (profile i).h (profile i).t (profile i).j
      (profile i).e (profile i).f (profile i).p,
    ∃ sel : Fin (n (profile i).h (profile i).j (profile i).e) →
      Aug (profile i).h (profile i).t (profile i).j
        (profile i).e (profile i).f (profile i).p,
      Verified d sel (profile i).baseRank (profile i).fillRank := by
  fin_cases i
  · exact SatelliteJetTemplates.Tile0.verified
  · exact SatelliteJetTemplates.Tile1.verified
  · exact SatelliteJetTemplates.Tile2.verified
  · exact SatelliteJetTemplates.Tile3.verified
  · exact SatelliteJetTemplates.Tile4.verified
  · exact SatelliteJetTemplates.Tile5.verified
  · exact SatelliteJetTemplates.Tile6.verified
  · exact SatelliteJetTemplates.Tile7.verified
  · exact SatelliteJetTemplates.Tile8.verified
  · exact SatelliteJetTemplates.Tile9.verified
  · exact SatelliteJetTemplates.Tile10.verified
  · exact SatelliteJetTemplates.Tile11.verified
  · exact SatelliteJetTemplates.Tile12.verified
  · exact SatelliteJetTemplates.Tile13.verified
  · exact SatelliteJetTemplates.Tile14.verified
  · exact SatelliteJetTemplates.Tile15.verified
  · exact SatelliteJetTemplates.Tile16.verified
  · exact SatelliteJetTemplates.Tile17.verified
  · exact SatelliteJetTemplates.Tile18.verified
  · exact SatelliteJetTemplates.Tile19.verified
  · exact SatelliteJetTemplates.Tile20.verified
  · exact SatelliteJetTemplates.Tile21.verified
  · exact SatelliteJetTemplates.Tile22.verified
  · exact SatelliteJetTemplates.Tile23.verified
  · exact SatelliteJetTemplates.Tile24.verified
  · exact SatelliteJetTemplates.Tile25.verified
  · exact SatelliteJetTemplates.Tile26.verified
  · exact SatelliteJetTemplates.Tile27.verified
  · exact SatelliteJetTemplates.Tile28.verified
  · exact SatelliteJetTemplates.Tile29.verified
  · exact SatelliteJetTemplates.Tile30.verified
  · exact SatelliteJetTemplates.Tile31.verified
  · exact SatelliteJetTemplates.Tile32.verified
  · exact SatelliteJetTemplates.Tile33.verified
  · exact SatelliteJetTemplates.Tile34.verified
  · exact SatelliteJetTemplates.Tile35.verified
  · exact SatelliteJetTemplates.Tile36.verified
  · exact SatelliteJetTemplates.Tile37.verified
  · exact SatelliteJetTemplates.Tile38.verified
  · exact SatelliteJetTemplates.Tile39.verified

/-- One actual nonzero perturbation works for all prefixes of a
selected finite profile. -/
theorem all_prefixes (i : Fin 40) :
    ∃ d : Data (profile i).h (profile i).t (profile i).j
      (profile i).e (profile i).f (profile i).p,
      Respects d ∧ ∃ eps : ℂ,eps ≠ 0 ∧ ∀ l ≤ (profile i).p,
        prefixCount (profile i).h (profile i).j (profile i).e l
          (profile i).baseRank (profile i).fillRank ≤ (prefixMatrix d l eps).rank := by
  obtain ⟨d,sel,hc⟩ := verified i
  obtain ⟨eps,he,hp⟩ := simultaneous_prefixes d sel
    (profile i).baseRank (profile i).fillRank hc
  exact ⟨d,hc.support,eps,he,hp⟩

/-- The complete table interface for the 36 residual joint cases. -/
theorem joint_verified (a : Fin 4) (j e : Fin 3) :
    ∃ d : Data (jointProfile a j e).h (jointProfile a j e).t
      (jointProfile a j e).j (jointProfile a j e).e
      (jointProfile a j e).f (jointProfile a j e).p,
    ∃ sel : Fin (n (jointProfile a j e).h (jointProfile a j e).j
      (jointProfile a j e).e) →
      Aug (jointProfile a j e).h (jointProfile a j e).t
        (jointProfile a j e).j (jointProfile a j e).e
        (jointProfile a j e).f (jointProfile a j e).p,
      Verified d sel (jointProfile a j e).baseRank (jointProfile a j e).fillRank := by
  have H := verified (jointIndex a j e)
  rwa [joint_profile_eq] at H

/-- The remaining four whole three-satellite cross profiles. -/
theorem cross_verified (a : Fin 4) :
    ∃ d : Data (crossProfile a).h (crossProfile a).t
      (crossProfile a).j (crossProfile a).e (crossProfile a).f (crossProfile a).p,
    ∃ sel : Fin (n (crossProfile a).h (crossProfile a).j (crossProfile a).e) →
      Aug (crossProfile a).h (crossProfile a).t (crossProfile a).j
        (crossProfile a).e (crossProfile a).f (crossProfile a).p,
      Verified d sel (crossProfile a).baseRank (crossProfile a).fillRank := by
  have H := verified (crossIndex a)
  rwa [cross_profile_eq] at H

#print axioms joint_verified
#print axioms cross_verified

#print axioms verified
#print axioms all_prefixes

end ResearchVerification.Friedland.SquareH2.SatelliteJetLibrary
