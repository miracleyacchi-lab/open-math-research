import Case3aD7Chart1031

namespace RectangularH3.Case3aD7
open Matrix
noncomputable section

abbrev F6 := F (6:G)

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData6 : Array (Array ℕ) := #[#[74,10,60,78,52,45,40,55,49,55,77,83,7,85,88,60,85,40],#[16,28,29,54,86,7,13,52,65,60,33,90,15,18,11,67,73,63],#[29,41,65,80,54,43,38,93,9,38,94,4,24,47,94,1,77,84],#[71,23,49,100,89,67,26,27,83,69,13,9,66,66,59,38,54,51],#[6,18,0,43,21,24,69,0,97,100,91,91,44,85,9,5,78,50],#[12,85,84,11,42,88,74,74,87,54,36,50,29,61,43,87,61,25],#[24,60,7,52,100,60,42,61,61,75,30,42,15,15,11,86,91,29],#[48,60,73,16,48,36,73,84,64,3,20,34,56,58,40,8,81,48],#[30,88,32,46,85,92,88,1,83,14,79,19,30,4,95,57,93,70],#[80,92,76,1,45,91,5,67,79,16,85,19,6,27,97,87,97,64],#[80,6,14,67,74,94,28,26,70,85,84,38,1,31,3,58,17,20],#[65,9,31,48,1,78,89,78,39,51,94,53,46,8,55,71,29,62],#[37,21,30,16,72,98,93,9,35,39,22,64,81,72,58,58,81,75],#[68,6,70,84,96,72,15,94,86,16,42,53,61,13,85,69,91,33],#[16,60,41,28,96,74,58,43,100,50,88,53,77,48,38,89,22,0],#[20,8,37,40,84,79,43,1,72,53,35,34,27,56,99,21,48,69],#[97,59,12,88,1,31,70,57,52,78,18,35,61,47,42,58,16,77],#[55,79,49,30,55,39,97,27,89,78,86,46,86,73,16,90,1,51]]
def residueData6 : Array (Array ℕ) := #[#[61,0,0,43,58,72,70,52,42,89,4,34,66,45,18,50,89,79],#[0,61,0,43,24,55,28,94,41,80,12,76,41,54,51,66,80,45],#[0,0,61,77,74,80,63,1,16,73,96,94,50,45,85,74,98,46],#[16,0,0,41,93,52,25,31,83,4,59,42,79,86,46,91,2,32],#[15,0,0,100,60,84,73,50,60,90,66,74,34,28,95,38,63,71],#[26,0,0,64,1,77,48,45,87,3,71,28,7,56,92,17,3,65],#[34,0,0,29,80,65,61,75,96,6,31,84,35,92,98,65,52,81],#[0,20,0,29,54,23,85,54,36,61,93,63,60,70,42,5,91,96],#[0,34,0,8,89,99,87,3,30,69,95,42,30,37,10,90,3,7],#[0,46,0,41,35,79,10,91,69,7,76,82,20,83,63,7,54,8],#[0,16,0,100,91,81,9,36,73,6,97,5,15,74,84,34,85,43],#[0,15,0,64,84,49,100,93,20,81,11,21,12,47,25,79,81,92],#[46,0,0,8,72,69,66,21,80,25,99,56,68,14,57,59,45,28],#[0,0,31,12,15,61,65,50,51,14,37,54,51,92,70,76,13,51],#[0,0,20,66,64,43,19,14,93,92,53,36,76,14,84,55,87,70],#[0,0,34,10,49,69,73,88,22,43,2,27,17,86,4,66,51,80],#[0,0,46,17,87,26,96,67,95,8,69,62,38,28,39,32,41,26],#[0,0,16,23,57,7,23,30,62,7,88,18,91,56,8,9,26,11]]

def invNum6 (i j : F6) : ℤ := ((inverseData6[i.val]!)[j.val]! : ℕ)
def small6 (i j : F6) : ℤ := ((residueData6[i.val]!)[j.val]! : ℕ)
def inverse6 : Matrix F6 F6 (ZMod 101) := fun i j => (invNum6 i j : ZMod 101)
def intDot6 (i j : F6) : ℤ := ∑ k, small6 i k * invNum6 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue6 : ∀ i j : F6, raw (6:G) i j % 101 = small6 i j := by decide +kernel
theorem dot_residue6 : ∀ i j : F6, intDot6 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry6 (i j : F6) :
    (((raw (6:G)).map (Int.castRingHom (ZMod 101)) * inverse6) i j) =
      (1 : Matrix F6 F6 (ZMod 101)) i j := by
  have hr (k : F6) : (raw (6:G) i k : ZMod 101) = (small6 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw (6:G) i k) 101]
    change (((raw (6:G) i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue6]
  calc
    _ = (intDot6 i j : ZMod 101) := by simp [intDot6, Matrix.mul_apply, inverse6, hr]
    _ = (1 : Matrix F6 F6 (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot6 i j) 101]
      change (((intDot6 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue6 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective6 : Function.Injective (scaled (6:G)).mulVec := by
  have hAB : (raw (6:G)).map (Int.castRingHom (ZMod 101)) * inverse6 = 1 :=
    Matrix.ext fun i j => inverse_entry6 i j
  have hs : Function.Surjective (scaled (6:G)).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F6 := ℂ) (raw (6:G)) inverse6 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue6
#print axioms dot_residue6
#print axioms scaled_injective6
end
end RectangularH3.Case3aD7
