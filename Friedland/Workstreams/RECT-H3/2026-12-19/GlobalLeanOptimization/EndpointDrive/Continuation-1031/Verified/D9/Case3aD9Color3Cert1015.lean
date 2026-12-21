import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData3 : Array (Array ℕ) := #[#[44,85,30,12,8,42,16,93,24,33,89,95,21,22,65,31,81,31],#[33,80,41,7,57,12,41,99,71,8,44,57,22,69,87,60,45,38],#[53,1,2,1,24,7,20,3,35,60,27,30,60,29,21,16,60,91],#[39,99,4,69,62,60,81,94,2,30,30,79,58,0,19,31,95,11],#[3,58,16,11,69,57,66,29,89,93,25,87,22,76,68,4,75,6],#[15,74,25,33,76,36,96,83,96,9,0,30,10,46,74,53,83,94],#[11,39,80,16,74,94,3,70,35,90,53,19,54,30,53,34,98,48],#[21,96,99,88,13,53,65,87,2,11,26,44,4,6,62,85,58,65],#[94,44,61,27,55,58,22,27,16,61,94,64,32,37,55,99,90,41],#[74,47,16,94,89,91,13,43,91,59,43,95,78,95,71,53,26,87],#[74,72,43,18,79,83,100,39,43,88,86,29,51,40,79,40,90,94],#[71,36,76,56,5,87,40,78,21,6,83,60,88,51,36,43,63,18],#[22,42,69,12,42,59,72,92,39,4,26,2,31,58,30,98,78,24],#[77,4,50,75,67,41,20,74,15,93,46,55,12,38,46,18,53,54],#[45,90,14,29,28,65,67,37,99,0,43,44,5,41,17,23,52,44],#[23,97,27,64,67,2,92,18,99,10,8,21,30,50,82,83,20,86],#[58,6,77,93,6,73,78,75,80,62,42,95,15,76,38,34,35,61],#[51,98,72,54,96,45,17,16,79,87,9,32,33,4,96,84,100,24]]
def residueData3 : Array (Array ℕ) := #[#[91,0,0,65,18,68,13,61,98,1,59,67,89,57,67,52,87,55],#[10,0,0,36,83,33,88,40,3,87,40,86,47,41,70,14,72,93],#[80,0,0,97,55,58,76,61,46,100,42,34,12,44,34,49,14,46],#[54,0,0,30,2,12,79,54,42,93,7,49,66,90,72,1,87,32],#[56,0,0,51,59,30,2,93,75,35,13,93,10,40,95,13,29,38],#[97,0,0,69,86,41,80,52,47,55,91,63,17,69,86,8,78,39],#[0,91,0,98,45,36,6,39,7,74,86,20,19,86,56,83,32,50],#[0,10,0,3,56,65,95,62,94,75,72,92,35,53,57,34,23,57],#[0,69,0,67,87,1,4,39,61,27,15,81,82,15,45,18,69,51],#[0,56,0,53,5,42,52,13,3,14,53,90,47,72,24,89,32,75],#[0,89,0,80,97,4,32,28,27,65,84,76,1,32,99,46,78,7],#[0,63,0,31,13,93,68,20,25,30,83,58,32,35,96,5,67,63],#[0,0,91,64,38,67,20,87,95,69,20,41,4,94,24,74,63,98],#[0,0,10,37,63,34,81,14,6,44,5,27,18,18,10,51,80,39],#[0,0,56,52,60,72,47,87,92,32,81,60,97,7,77,27,38,3],#[0,0,63,14,94,95,5,29,84,54,64,33,79,74,68,83,63,46],#[0,0,72,44,46,86,73,78,49,92,90,75,64,89,28,69,21,42],#[0,0,84,12,2,30,92,99,94,58,24,28,28,50,70,58,53,75]]

def invNum3 (i j : F) : ℤ := ((inverseData3[i.val]!)[j.val]! : ℕ)
def small3 (i j : F) : ℤ := ((residueData3[i.val]!)[j.val]! : ℕ)
def inverse3 : Matrix F F (ZMod 101) := fun i j => (invNum3 i j : ZMod 101)
def intDot3 (i j : F) : ℤ := ∑ k, small3 i k * invNum3 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue3 : ∀ i j : F, raw 3 i j % 101 = small3 i j := by decide +kernel
theorem dot_residue3 : ∀ i j : F, intDot3 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry3 (i j : F) :
    (((raw 3).map (Int.castRingHom (ZMod 101)) * inverse3) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 3 i k : ZMod 101) = (small3 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 3 i k) 101]
    change (((raw 3 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue3]
  calc
    _ = (intDot3 i j : ZMod 101) := by simp [intDot3, Matrix.mul_apply, inverse3, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot3 i j) 101]
      change (((intDot3 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue3 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective3 : Function.Injective (scaled 3).mulVec := by
  have hAB : (raw 3).map (Int.castRingHom (ZMod 101)) * inverse3 = 1 :=
    Matrix.ext fun i j => inverse_entry3 i j
  have hs : Function.Surjective (scaled 3).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 3) inverse3 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue3
#print axioms dot_residue3
#print axioms scaled_injective3
end
end RectangularH3.Case3aD9
