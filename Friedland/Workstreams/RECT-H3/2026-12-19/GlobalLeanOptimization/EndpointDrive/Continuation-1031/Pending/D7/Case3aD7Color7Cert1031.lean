import Case3aD7Chart1031

namespace RectangularH3.Case3aD7
open Matrix
noncomputable section

abbrev F7 := F (7:G)

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData7 : Array (Array ℕ) := #[#[86,24,76,12,100,59,22,20,35,70,34,0,41,47,46,18,99,9],#[49,59,39,32,91,25,24,74,21,3,60,52,52,27,65,19,70,72],#[2,68,31,28,66,60,79,20,33,85,34,77,75,88,15,68,16,9],#[28,10,19,91,53,69,70,54,52,50,73,22,81,72,48,82,96,69],#[42,95,53,10,29,99,79,96,38,16,17,74,24,90,72,99,74,66],#[87,88,94,31,100,66,50,94,29,12,3,38,7,90,83,66,24,48],#[69,3,93,99,21,31,12,100,46,54,78,59,44,100,3,21,99,3],#[76,14,69,60,91,15,90,24,13,49,2,23,6,54,90,82,13,61],#[47,55,72,80,76,66,80,25,27,96,8,59,61,86,25,67,36,63],#[18,52,16,42,24,17,52,9,92,33,77,19,41,77,32,72,73,8],#[34,9,60,45,69,81,3,31,67,64,2,83,68,92,43,11,61,5],#[12,43,84,52,57,12,90,66,96,77,41,30,87,81,49,8,24,73],#[57,0,92,56,18,12,84,24,33,25,85,38,44,84,84,34,34,27],#[12,95,25,73,57,41,0,4,44,40,1,97,8,96,58,59,89,62],#[81,84,54,63,47,81,28,14,73,33,28,35,37,21,84,39,53,61],#[80,63,85,17,65,20,59,49,20,92,16,76,13,7,16,83,47,6],#[73,79,28,42,22,56,20,47,63,30,82,94,13,15,47,57,20,19],#[93,77,67,77,79,94,32,41,84,0,59,51,30,24,77,4,19,96]]
def residueData7 : Array (Array ℕ) := #[#[61,0,0,43,58,72,70,52,42,89,4,34,66,90,53,26,66,6],#[0,61,0,43,24,55,28,94,41,80,12,76,41,22,29,27,99,39],#[0,0,61,77,74,80,63,1,16,73,96,94,50,89,53,94,91,82],#[14,0,0,68,54,77,76,85,87,40,19,71,34,16,8,15,34,99],#[47,0,0,53,33,28,44,14,57,3,54,74,19,14,79,63,7,49],#[77,0,0,13,48,62,16,40,89,96,100,3,7,91,6,54,90,19],#[38,0,0,3,4,50,55,27,64,4,49,48,79,83,12,25,68,95],#[0,64,0,3,33,41,22,76,24,7,46,36,20,36,18,92,1,62],#[0,38,0,47,51,2,98,36,31,77,97,82,46,30,75,69,68,31],#[0,36,0,68,92,49,91,41,20,70,57,28,15,69,12,35,51,88],#[0,14,0,53,45,27,58,2,34,81,61,5,47,73,68,46,61,66],#[0,47,0,13,93,67,67,49,46,67,98,78,12,20,9,25,34,73],#[36,0,0,47,98,32,43,50,49,44,66,42,10,86,50,44,79,98],#[0,0,68,50,26,78,100,18,34,43,65,2,17,63,12,36,5,19],#[0,0,64,9,31,58,69,67,86,69,69,27,29,2,50,27,37,60],#[0,0,38,56,48,7,28,23,62,26,52,24,38,45,8,62,53,40],#[0,0,36,8,63,76,80,43,65,7,84,62,45,52,79,18,2,30],#[0,0,14,82,9,24,75,94,82,22,77,38,91,35,6,1,69,24]]

def invNum7 (i j : F7) : ℤ := ((inverseData7[i.val]!)[j.val]! : ℕ)
def small7 (i j : F7) : ℤ := ((residueData7[i.val]!)[j.val]! : ℕ)
def inverse7 : Matrix F7 F7 (ZMod 101) := fun i j => (invNum7 i j : ZMod 101)
def intDot7 (i j : F7) : ℤ := ∑ k, small7 i k * invNum7 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue7 : ∀ i j : F7, raw (7:G) i j % 101 = small7 i j := by decide +kernel
theorem dot_residue7 : ∀ i j : F7, intDot7 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry7 (i j : F7) :
    (((raw (7:G)).map (Int.castRingHom (ZMod 101)) * inverse7) i j) =
      (1 : Matrix F7 F7 (ZMod 101)) i j := by
  have hr (k : F7) : (raw (7:G) i k : ZMod 101) = (small7 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw (7:G) i k) 101]
    change (((raw (7:G) i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue7]
  calc
    _ = (intDot7 i j : ZMod 101) := by simp [intDot7, Matrix.mul_apply, inverse7, hr]
    _ = (1 : Matrix F7 F7 (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot7 i j) 101]
      change (((intDot7 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue7 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective7 : Function.Injective (scaled (7:G)).mulVec := by
  have hAB : (raw (7:G)).map (Int.castRingHom (ZMod 101)) * inverse7 = 1 :=
    Matrix.ext fun i j => inverse_entry7 i j
  have hs : Function.Surjective (scaled (7:G)).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F7 := ℂ) (raw (7:G)) inverse7 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue7
#print axioms dot_residue7
#print axioms scaled_injective7
end
end RectangularH3.Case3aD7
