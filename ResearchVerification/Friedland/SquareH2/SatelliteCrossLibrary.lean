import ResearchVerification.Friedland.SatelliteCrossData0
import ResearchVerification.Friedland.SatelliteCrossData1
import ResearchVerification.Friedland.SatelliteCrossData2
import ResearchVerification.Friedland.SatelliteCrossData3

/-! Exact finite lookup of all twenty-two ordinary cross profiles in
the original uniform satellite proof. The rank of every prefix is
taken from the same original data, not a new choice at each prefix. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossLibrary

open SatelliteCrossCertificates

structure Profile where
  b : ℕ
  c : ℕ
  r : ℕ
  s : ℕ
  e : ℕ
  kr : ℕ
  ks : ℕ

def profile (i : Fin 22) : Profile :=
  (![
    (⟨2,2,3,3,0,1,1⟩ : Profile),
    (⟨2,3,3,3,1,1,0⟩ : Profile),
    (⟨4,3,6,3,2,1,0⟩ : Profile),
    (⟨6,3,9,3,3,1,0⟩ : Profile),
    (⟨3,3,3,3,3,0,0⟩ : Profile),
    (⟨4,3,4,3,4,0,0⟩ : Profile),
    (⟨5,3,5,3,5,0,0⟩ : Profile),
    (⟨3,1,3,0,2,0,2⟩ : Profile),
    (⟨3,2,3,0,4,0,2⟩ : Profile),
    (⟨3,3,3,0,6,0,2⟩ : Profile),
    (⟨4,3,4,0,8,0,2⟩ : Profile),
    (⟨5,3,5,0,10,0,2⟩ : Profile),
    (⟨2,1,3,0,1,1,2⟩ : Profile),
    (⟨2,2,3,0,2,1,2⟩ : Profile),
    (⟨2,3,3,0,3,1,2⟩ : Profile),
    (⟨4,1,6,0,2,1,2⟩ : Profile),
    (⟨4,2,6,0,4,1,2⟩ : Profile),
    (⟨4,3,6,0,6,1,2⟩ : Profile),
    (⟨6,1,9,0,3,1,2⟩ : Profile),
    (⟨6,2,9,0,6,1,2⟩ : Profile),
    (⟨6,3,9,0,9,1,2⟩ : Profile),
    (⟨6,3,8,0,10,2,2⟩ : Profile)
  ] : Fin 22 → Profile) i

theorem profile_card (i : Fin 22) :
    (profile i).r*(profile i).c+(profile i).s*(profile i).b+3*(profile i).e=
      3*(profile i).b*(profile i).c := by
  fin_cases i <;> decide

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

#print axioms profile_card
#print axioms verified
#print axioms all_prefixes

end ResearchVerification.Friedland.SquareH2.SatelliteCrossLibrary
