import SeedData
import Unit0
import Unit1
import Unit4
import Unit8

namespace ResearchVerification.Friedland.SquareH2.DiagonalStack

open Matrix RestrictedDirectJet

theorem exact_of_certificates (L : Frozen.Remaining)
    (h2 : IsUnit ((directMinor data2 sel2).map (Int.castRingHom ℂ)))
    (h3 : IsUnit ((directMinor data3 sel3).map (Int.castRingHom ℂ)))
    (h5 : IsUnit ((directMinor data5 sel5).map (Int.castRingHom ℂ)))
    (h6 : IsUnit ((directMinor data6 sel6).map (Int.castRingHom ℂ)))
    (h7 : IsUnit ((directMinor data7 sel7).map (Int.castRingHom ℂ)))
    (h9 : IsUnit ((directMinor data9 sel9).map (Int.castRingHom ℂ)))
    (h10 : IsUnit ((directMinor data10 sel10).map (Int.castRingHom ℂ)))
    (h11 : IsUnit ((directMinor data11 sel11).map (Int.castRingHom ℂ))) :
    H2AnchorEquivalence.H2Exact :=
  exact_of_units (Frozen.entries L) ⟨AllJetUnits.unit0,AllJetUnits.unit1,h2,h3,AllJetUnits.unit4,h5,h6,h7,AllJetUnits.unit8,h9,h10,h11⟩

end ResearchVerification.Friedland.SquareH2.DiagonalStack
