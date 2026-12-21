import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData6 : Array (Array ℕ) := #[#[82,20,67,6,53,13,2,27,36,27,57,53,36,22,22,59,37,97],#[53,64,77,27,93,11,39,40,33,5,9,70,60,24,17,0,32,72],#[75,78,31,1,74,42,74,14,58,31,23,44,56,46,25,47,4,84],#[21,75,46,29,10,33,42,15,96,84,15,50,67,4,52,83,63,38],#[50,75,5,15,64,14,85,81,73,2,16,41,75,82,15,62,40,42],#[83,25,99,6,14,0,67,88,55,79,0,29,21,44,31,70,94,22],#[19,72,71,30,24,6,13,98,73,14,55,8,51,44,87,74,50,85],#[31,28,26,56,5,45,44,60,23,68,29,14,43,90,17,93,22,56],#[63,7,78,36,69,72,72,100,51,84,60,65,71,21,88,51,85,5],#[43,33,84,1,61,55,13,26,42,9,78,7,70,73,10,56,22,7],#[39,33,45,96,69,72,21,25,4,21,13,36,75,26,80,83,66,6],#[54,34,74,49,75,63,96,45,68,70,5,36,66,55,69,65,60,58],#[11,40,27,57,96,33,88,64,48,81,33,80,25,52,82,92,24,38],#[30,15,20,51,55,80,42,6,98,11,59,44,92,97,60,80,33,20],#[6,90,69,82,26,19,18,74,85,67,54,35,80,8,62,40,5,61],#[51,76,39,71,17,57,44,32,73,4,23,60,84,6,52,81,79,81],#[89,7,79,74,87,40,99,32,90,62,86,56,91,20,58,32,81,25],#[82,52,21,25,35,21,38,69,18,49,6,53,57,100,37,16,28,38]]
def residueData6 : Array (Array ℕ) := #[#[91,0,0,36,65,18,13,61,98,1,59,67,73,89,57,52,87,55],#[10,0,0,65,36,83,88,40,3,52,59,11,89,98,40,32,36,65],#[29,0,0,15,6,81,80,91,42,100,42,34,28,12,44,49,14,46],#[80,0,0,48,40,28,6,18,47,88,14,53,22,2,4,17,47,38],#[69,0,0,61,78,32,91,26,67,93,69,73,30,47,55,24,77,81],#[54,0,0,75,45,71,34,67,68,84,6,4,76,26,34,61,100,51],#[0,91,0,63,98,45,6,39,7,74,86,20,3,19,86,83,32,50],#[0,10,0,38,3,56,95,62,94,10,86,47,59,30,32,20,62,4],#[0,37,0,1,51,51,68,35,3,27,15,81,98,82,15,18,69,51],#[0,2,0,84,37,70,96,38,25,48,5,52,77,81,84,99,8,7],#[0,88,0,31,57,80,42,10,12,14,3,64,4,35,44,15,26,92],#[0,46,0,5,29,26,39,18,77,55,31,63,64,43,7,76,60,28],#[0,0,91,35,64,38,20,87,95,69,20,41,76,4,94,74,63,98],#[0,0,10,66,37,63,81,14,6,53,20,61,47,1,89,30,40,24],#[0,0,75,23,23,70,92,47,84,32,81,60,25,97,7,27,38,3],#[0,0,69,13,86,3,17,77,94,12,27,46,99,33,19,98,41,42],#[0,0,19,6,97,90,39,100,33,54,97,10,34,18,34,73,7,47],#[0,0,56,14,21,4,29,79,35,39,26,13,39,25,10,13,55,67]]

def invNum6 (i j : F) : ℤ := ((inverseData6[i.val]!)[j.val]! : ℕ)
def small6 (i j : F) : ℤ := ((residueData6[i.val]!)[j.val]! : ℕ)
def inverse6 : Matrix F F (ZMod 101) := fun i j => (invNum6 i j : ZMod 101)
def intDot6 (i j : F) : ℤ := ∑ k, small6 i k * invNum6 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue6 : ∀ i j : F, raw 6 i j % 101 = small6 i j := by decide +kernel
theorem dot_residue6 : ∀ i j : F, intDot6 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry6 (i j : F) :
    (((raw 6).map (Int.castRingHom (ZMod 101)) * inverse6) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 6 i k : ZMod 101) = (small6 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 6 i k) 101]
    change (((raw 6 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue6]
  calc
    _ = (intDot6 i j : ZMod 101) := by simp [intDot6, Matrix.mul_apply, inverse6, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot6 i j) 101]
      change (((intDot6 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue6 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective6 : Function.Injective (scaled 6).mulVec := by
  have hAB : (raw 6).map (Int.castRingHom (ZMod 101)) * inverse6 = 1 :=
    Matrix.ext fun i j => inverse_entry6 i j
  have hs : Function.Surjective (scaled 6).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 6) inverse6 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue6
#print axioms dot_residue6
#print axioms scaled_injective6
end
end RectangularH3.Case3aD9
