import FiveCorePolesModularRank
import Poles_Exception
import Lean.Elab.Tactic.Omega

namespace RectH3.Generated.Poles_Exception
open RectangularH3.FiveCorePoles

def actualRow0Int : Matrix (Fin 5) (Fin 2) ℤ :=
  fun z v => targetF z ⟨0+v.val, by omega⟩

theorem actualRow0_inj :
    Function.Injective (actualRow0Int.map (Int.castRingHom ℂ)).mulVec := by
  have hc : rowMap0CertCols = id := by decide +kernel
  have h := rowMap0CertCheck
  rw [hc] at h
  exact injective_int_cotangent_of_mod_rows actualRow0Int rowMap0CertRows rowMap0CertInv h

#print axioms actualRow0_inj

def actualRow1Int : Matrix (Fin 5) (Fin 2) ℤ :=
  fun z v => targetF z ⟨2+v.val, by omega⟩

theorem actualRow1_inj :
    Function.Injective (actualRow1Int.map (Int.castRingHom ℂ)).mulVec := by
  have hc : rowMap1CertCols = id := by decide +kernel
  have h := rowMap1CertCheck
  rw [hc] at h
  exact injective_int_cotangent_of_mod_rows actualRow1Int rowMap1CertRows rowMap1CertInv h

#print axioms actualRow1_inj

def actualRow2Int : Matrix (Fin 5) (Fin 2) ℤ :=
  fun z v => targetF z ⟨4+v.val, by omega⟩

theorem actualRow2_inj :
    Function.Injective (actualRow2Int.map (Int.castRingHom ℂ)).mulVec := by
  have hc : rowMap2CertCols = id := by decide +kernel
  have h := rowMap2CertCheck
  rw [hc] at h
  exact injective_int_cotangent_of_mod_rows actualRow2Int rowMap2CertRows rowMap2CertInv h

#print axioms actualRow2_inj

def actualRow3Int : Matrix (Fin 5) (Fin 2) ℤ :=
  fun z v => targetF z ⟨6+v.val, by omega⟩

theorem actualRow3_inj :
    Function.Injective (actualRow3Int.map (Int.castRingHom ℂ)).mulVec := by
  have hc : rowMap3CertCols = id := by decide +kernel
  have h := rowMap3CertCheck
  rw [hc] at h
  exact injective_int_cotangent_of_mod_rows actualRow3Int rowMap3CertRows rowMap3CertInv h

#print axioms actualRow3_inj

def actualRow4Int : Matrix (Fin 5) (Fin 2) ℤ :=
  fun z v => targetF z ⟨8+v.val, by omega⟩

theorem actualRow4_inj :
    Function.Injective (actualRow4Int.map (Int.castRingHom ℂ)).mulVec := by
  have hc : rowMap4CertCols = id := by decide +kernel
  have h := rowMap4CertCheck
  rw [hc] at h
  exact injective_int_cotangent_of_mod_rows actualRow4Int rowMap4CertRows rowMap4CertInv h

#print axioms actualRow4_inj

def actualRow5Int : Matrix (Fin 5) (Fin 2) ℤ :=
  fun z v => targetF z ⟨10+v.val, by omega⟩

theorem actualRow5_inj :
    Function.Injective (actualRow5Int.map (Int.castRingHom ℂ)).mulVec := by
  have hc : rowMap5CertCols = id := by decide +kernel
  have h := rowMap5CertCheck
  rw [hc] at h
  exact injective_int_cotangent_of_mod_rows actualRow5Int rowMap5CertRows rowMap5CertInv h

#print axioms actualRow5_inj

end RectH3.Generated.Poles_Exception
