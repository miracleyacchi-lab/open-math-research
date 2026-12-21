import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData5 : Array (Array ℕ) := #[#[57,59,91,9,12,26,21,18,85,96,44,15,67,83,48,31,64,42],#[2,98,2,87,49,82,49,38,53,40,63,93,73,42,1,61,52,80],#[57,73,14,97,31,93,66,59,45,42,92,51,57,28,11,60,0,23],#[52,3,88,62,52,88,12,84,71,64,30,97,61,14,98,17,82,89],#[66,72,35,77,62,44,27,55,38,33,43,62,56,58,48,99,92,4],#[0,81,100,18,95,40,30,2,43,72,81,26,47,12,0,36,69,1],#[26,99,17,90,38,19,75,80,32,98,66,62,59,70,38,45,41,50],#[60,96,52,54,48,45,6,69,72,25,71,25,89,35,95,66,32,74],#[38,11,42,27,41,33,72,0,38,57,33,14,77,5,72,40,84,47],#[1,52,93,32,96,65,7,7,96,55,17,54,35,46,1,14,97,29],#[7,71,39,77,13,78,92,11,64,76,46,72,33,23,38,13,83,2],#[9,60,75,83,16,81,56,2,19,72,22,81,56,43,14,46,1,24],#[77,59,80,57,57,52,26,63,83,14,20,62,14,89,71,80,68,54],#[83,31,71,29,82,31,66,85,89,65,66,13,93,60,51,42,58,44],#[21,5,88,76,33,99,38,3,38,65,52,47,22,29,57,88,14,67],#[59,47,58,24,28,77,42,79,44,78,71,83,22,17,54,88,89,17],#[98,21,48,2,52,63,63,62,99,40,94,84,3,11,95,28,57,66],#[36,37,79,70,43,20,13,18,95,59,29,22,18,84,36,16,62,50]]
def residueData5 : Array (Array ℕ) := #[#[91,0,0,36,65,68,13,61,98,1,59,67,73,89,67,52,87,55],#[10,0,0,65,36,33,88,40,3,1,73,72,94,66,49,25,11,42],#[37,0,0,95,40,30,79,55,99,100,42,34,28,12,34,49,14,46],#[2,0,0,61,45,78,80,88,75,67,12,70,72,47,86,13,95,3],#[88,0,0,23,37,72,37,18,85,20,7,22,76,15,62,17,51,39],#[46,0,0,56,60,38,6,65,67,72,100,49,27,46,65,47,77,24],#[0,91,0,63,98,36,6,39,7,74,86,20,3,19,56,83,32,50],#[0,10,0,38,3,65,95,62,94,74,91,23,26,47,50,3,47,29],#[0,75,0,40,37,4,52,60,72,27,15,81,98,82,45,18,69,51],#[0,69,0,31,29,71,68,96,27,9,62,42,50,35,96,46,57,67],#[0,19,0,15,62,50,87,38,71,66,53,94,64,52,88,99,71,63],#[0,56,0,98,5,32,96,25,12,76,79,90,44,45,89,42,26,31],#[0,0,91,35,64,67,20,87,95,69,20,41,76,4,24,74,63,98],#[0,0,10,66,37,34,81,14,6,69,47,32,19,79,7,55,1,73],#[0,0,80,11,86,86,5,95,97,32,81,60,25,97,77,27,38,3],#[0,0,54,6,21,62,92,51,49,78,52,76,21,18,70,69,27,99],#[0,0,56,42,24,65,88,77,69,67,64,21,39,96,81,98,23,75],#[0,0,97,32,28,82,17,48,33,19,63,33,71,52,67,63,7,85]]

def invNum5 (i j : F) : ℤ := ((inverseData5[i.val]!)[j.val]! : ℕ)
def small5 (i j : F) : ℤ := ((residueData5[i.val]!)[j.val]! : ℕ)
def inverse5 : Matrix F F (ZMod 101) := fun i j => (invNum5 i j : ZMod 101)
def intDot5 (i j : F) : ℤ := ∑ k, small5 i k * invNum5 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue5 : ∀ i j : F, raw 5 i j % 101 = small5 i j := by decide +kernel
theorem dot_residue5 : ∀ i j : F, intDot5 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry5 (i j : F) :
    (((raw 5).map (Int.castRingHom (ZMod 101)) * inverse5) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 5 i k : ZMod 101) = (small5 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 5 i k) 101]
    change (((raw 5 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue5]
  calc
    _ = (intDot5 i j : ZMod 101) := by simp [intDot5, Matrix.mul_apply, inverse5, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot5 i j) 101]
      change (((intDot5 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue5 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective5 : Function.Injective (scaled 5).mulVec := by
  have hAB : (raw 5).map (Int.castRingHom (ZMod 101)) * inverse5 = 1 :=
    Matrix.ext fun i j => inverse_entry5 i j
  have hs : Function.Surjective (scaled 5).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 5) inverse5 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue5
#print axioms dot_residue5
#print axioms scaled_injective5
end
end RectangularH3.Case3aD9
