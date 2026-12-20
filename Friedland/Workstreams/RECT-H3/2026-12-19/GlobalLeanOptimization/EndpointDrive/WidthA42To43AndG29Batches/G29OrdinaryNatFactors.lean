import G29FastParkMiller
import G29Block01SharedNumericList
namespace RectangularH3.External.G29

def pmResidue01 (x j : Nat) : Nat := pmJump (x*72+j+1) % 1009

def normalizedNat01 (k x start j inv : Nat) : Nat :=
  (pmResidue01 x j + 1009 -
    (pmResidue01 k j * inv * pmResidue01 x start) % 1009) % 1009

def crossXNat01 (k x : Nat) : List Nat :=
  (List.range 24).map (fun i => normalizedNat01 k x 0 (i+1) (if k=0 then 94 else 680))

def crossYNat01 (k y : Nat) : List Nat :=
  (List.range 46).map (fun j => normalizedNat01 k y 25 (25+j+1) (if k=0 then 337 else 838))

def ordinaryDotNatFast01 (k x y : Nat) : Nat :=
  fastBilinear01 (crossXNat01 k x) (crossYNat01 k y)
    (if k=0 then qMatrixList0 else qMatrixList1) % 1009

theorem crossXNat01_length (k x : Nat) : (crossXNat01 k x).length = 24 := by
  simp [crossXNat01]
theorem crossYNat01_length (k y : Nat) : (crossYNat01 k y).length = 46 := by
  simp [crossYNat01]
theorem crossXNat01_get (k x : Nat) (i : Fin 24) :
    (crossXNat01 k x)[i.val]! = normalizedNat01 k x 0 (i.val+1) (if k=0 then 94 else 680) := by
  have h : i.val < (crossXNat01 k x).length := by simpa only [crossXNat01_length]
    using i.isLt
  rw [getElem!_pos (crossXNat01 k x) i.val h]
  simp [crossXNat01]
theorem crossYNat01_get (k y : Nat) (j : Fin 46) :
    (crossYNat01 k y)[j.val]! = normalizedNat01 k y 25 (25+j.val+1) (if k=0 then 337 else 838) := by
  have h : j.val < (crossYNat01 k y).length := by simpa only [crossYNat01_length]
    using j.isLt
  rw [getElem!_pos (crossYNat01 k y) j.val h]
  simp [crossYNat01]

#print axioms crossXNat01_get
#print axioms crossYNat01_get
end RectangularH3.External.G29
