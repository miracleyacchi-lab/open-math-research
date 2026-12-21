import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData2 : Array (Array ℕ) := #[#[82,37,29,56,22,26,35,91,22,32,35,93,76,27,35,89,95,15],#[38,33,8,96,69,0,5,7,52,78,82,78,82,60,39,51,18,73],#[18,52,91,40,0,71,74,38,6,56,29,20,81,55,93,2,67,26],#[61,15,67,42,78,91,78,25,66,91,27,14,46,95,87,0,78,34],#[82,41,51,20,29,41,54,41,54,90,35,46,79,96,8,53,83,2],#[87,83,33,64,43,20,31,13,25,86,79,24,59,27,54,87,71,51],#[82,28,28,19,66,81,67,82,7,85,9,82,87,68,10,18,77,54],#[40,31,12,8,50,42,17,80,63,68,5,90,95,30,59,75,27,7],#[10,49,84,77,20,52,75,100,76,66,42,34,42,90,68,10,95,25],#[15,8,81,59,1,91,94,63,31,5,87,55,20,31,75,62,31,16],#[58,86,6,28,22,26,13,14,72,27,25,10,57,46,98,81,74,1],#[76,9,41,5,19,13,86,64,56,100,58,57,16,42,39,64,92,21],#[62,71,55,74,99,87,97,94,6,100,66,74,68,56,41,15,41,13],#[18,91,17,62,0,75,40,44,83,80,100,63,44,24,62,56,70,82],#[66,63,1,61,56,44,18,90,78,55,52,52,79,38,37,67,91,58],#[49,45,26,53,35,76,88,7,75,33,14,78,90,62,78,56,2,20],#[4,93,78,52,90,91,83,85,13,66,90,40,35,78,23,11,51,94],#[93,36,43,52,39,45,17,15,20,44,94,8,61,27,86,0,19,7]]
def residueData2 : Array (Array ℕ) := #[#[91,0,36,65,18,68,13,61,98,1,59,73,89,57,67,52,87,55],#[10,0,65,36,83,33,88,40,3,76,29,76,2,49,53,50,81,13],#[69,0,4,92,51,79,13,41,94,100,42,28,12,44,34,49,14,46],#[56,0,71,97,21,17,38,55,45,84,13,53,98,10,11,52,80,61],#[89,0,50,84,2,26,43,91,43,55,2,57,66,16,42,51,95,84],#[63,0,32,30,97,30,74,88,82,82,60,6,28,40,88,71,47,87],#[0,91,63,98,45,36,6,39,7,74,86,3,19,86,56,83,32,50],#[0,10,38,3,56,65,95,62,94,69,32,64,81,19,85,6,89,21],#[0,56,7,75,77,24,6,8,50,27,15,98,82,15,45,18,69,51],#[0,63,99,67,2,9,2,60,97,55,84,34,30,8,71,83,48,83],#[0,72,37,7,5,91,82,35,68,30,44,48,47,33,14,95,57,58],#[0,84,56,53,91,4,73,96,78,8,7,21,23,32,63,57,8,24],#[0,0,35,64,38,67,20,87,95,69,20,76,4,94,24,74,63,98],#[0,0,66,37,63,34,81,14,6,93,92,39,33,56,22,9,90,25],#[0,0,60,16,74,11,20,80,87,32,81,25,97,7,77,27,38,3],#[0,0,55,52,78,42,74,95,90,39,90,87,1,98,16,74,44,94],#[0,0,43,19,94,88,4,47,86,58,76,4,79,76,6,92,27,45],#[0,0,76,14,14,86,75,51,63,2,58,27,58,89,27,35,41,43]]

def invNum2 (i j : F) : ℤ := ((inverseData2[i.val]!)[j.val]! : ℕ)
def small2 (i j : F) : ℤ := ((residueData2[i.val]!)[j.val]! : ℕ)
def inverse2 : Matrix F F (ZMod 101) := fun i j => (invNum2 i j : ZMod 101)
def intDot2 (i j : F) : ℤ := ∑ k, small2 i k * invNum2 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue2 : ∀ i j : F, raw 2 i j % 101 = small2 i j := by decide +kernel
theorem dot_residue2 : ∀ i j : F, intDot2 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry2 (i j : F) :
    (((raw 2).map (Int.castRingHom (ZMod 101)) * inverse2) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 2 i k : ZMod 101) = (small2 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 2 i k) 101]
    change (((raw 2 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue2]
  calc
    _ = (intDot2 i j : ZMod 101) := by simp [intDot2, Matrix.mul_apply, inverse2, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot2 i j) 101]
      change (((intDot2 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue2 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective2 : Function.Injective (scaled 2).mulVec := by
  have hAB : (raw 2).map (Int.castRingHom (ZMod 101)) * inverse2 = 1 :=
    Matrix.ext fun i j => inverse_entry2 i j
  have hs : Function.Surjective (scaled 2).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 2) inverse2 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue2
#print axioms dot_residue2
#print axioms scaled_injective2
end
end RectangularH3.Case3aD9
