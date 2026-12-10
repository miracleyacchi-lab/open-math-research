import ResearchVerification.Friedland.SatelliteCrossCertificates

namespace ResearchVerification.Friedland.SquareH2.SatelliteCrossLibrary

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


#print axioms profile_card

end ResearchVerification.Friedland.SquareH2.SatelliteCrossLibrary
