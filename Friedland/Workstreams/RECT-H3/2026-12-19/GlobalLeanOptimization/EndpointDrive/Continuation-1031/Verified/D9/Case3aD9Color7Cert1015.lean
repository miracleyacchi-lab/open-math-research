import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData7 : Array (Array ℕ) := #[#[99,56,2,88,61,8,44,59,36,88,19,72,53,2,13,70,68,19],#[54,37,65,43,95,2,51,33,23,26,10,22,61,0,92,49,55,91],#[100,45,42,62,79,6,74,17,42,27,85,47,43,6,42,61,45,59],#[38,35,9,0,10,97,2,51,88,68,100,78,22,49,38,8,98,48],#[18,56,43,58,27,21,86,35,64,83,84,59,58,13,68,87,61,41],#[27,45,0,23,99,63,26,47,50,98,12,7,69,27,97,2,99,60],#[6,36,39,51,20,48,65,21,28,35,30,75,15,10,14,23,35,58],#[89,53,91,84,56,19,55,29,64,12,96,32,31,2,19,43,68,94],#[9,85,98,38,71,70,91,70,77,22,94,96,52,44,54,55,79,99],#[29,15,99,28,95,31,30,3,5,63,49,97,41,35,74,15,72,1],#[12,49,15,9,94,26,21,5,96,23,38,82,17,87,10,29,100,74],#[48,60,14,98,68,22,11,38,13,33,61,37,36,29,97,46,75,92],#[54,46,41,37,27,15,64,13,74,15,27,57,9,22,64,18,54,48],#[41,89,33,72,49,59,69,1,96,62,0,45,7,98,66,36,49,47],#[70,58,16,0,11,84,56,41,17,70,66,2,24,4,94,52,71,19],#[45,48,41,27,84,25,14,52,67,79,47,38,26,25,52,31,91,64],#[93,82,15,100,67,90,70,64,45,63,44,35,54,29,78,66,80,81],#[58,86,70,80,22,41,96,11,28,86,71,65,63,21,41,7,4,67]]
def residueData7 : Array (Array ℕ) := #[#[91,0,0,36,65,18,68,61,98,1,59,67,73,89,57,67,87,55],#[10,0,0,65,36,83,33,40,3,36,38,67,15,67,90,86,38,75],#[16,0,0,33,86,98,3,18,75,100,42,34,28,12,44,34,14,46],#[40,0,0,95,53,81,16,67,67,59,41,45,8,96,41,49,77,39],#[21,0,0,73,40,62,76,23,7,97,33,27,72,85,4,93,79,51],#[81,0,0,61,26,28,55,43,53,8,7,77,33,47,28,63,3,40],#[0,91,0,63,98,45,36,39,7,74,86,20,3,19,86,56,32,50],#[0,10,0,38,3,56,65,62,94,38,28,20,2,37,72,96,43,59],#[0,29,0,83,24,43,61,38,27,27,15,81,98,82,15,45,69,51],#[0,80,0,40,97,51,56,18,12,23,94,27,28,50,53,50,26,63],#[0,69,0,52,37,54,64,71,51,7,19,97,50,59,84,31,7,28],#[0,54,0,31,19,70,41,1,11,87,53,26,65,35,83,21,22,18],#[0,0,91,35,64,38,67,87,95,69,20,41,76,4,94,24,63,98],#[0,0,10,66,37,63,34,14,6,60,30,41,17,45,74,70,31,51],#[0,0,37,91,94,61,49,77,49,32,81,60,25,97,7,77,38,3],#[0,0,2,11,18,70,93,79,33,31,43,20,36,69,18,7,7,75],#[0,0,88,85,86,86,63,3,14,27,42,12,21,39,19,71,99,67],#[0,0,46,6,66,3,23,10,5,47,64,23,98,18,32,9,37,7]]

def invNum7 (i j : F) : ℤ := ((inverseData7[i.val]!)[j.val]! : ℕ)
def small7 (i j : F) : ℤ := ((residueData7[i.val]!)[j.val]! : ℕ)
def inverse7 : Matrix F F (ZMod 101) := fun i j => (invNum7 i j : ZMod 101)
def intDot7 (i j : F) : ℤ := ∑ k, small7 i k * invNum7 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue7 : ∀ i j : F, raw 7 i j % 101 = small7 i j := by decide +kernel
theorem dot_residue7 : ∀ i j : F, intDot7 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry7 (i j : F) :
    (((raw 7).map (Int.castRingHom (ZMod 101)) * inverse7) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 7 i k : ZMod 101) = (small7 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 7 i k) 101]
    change (((raw 7 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue7]
  calc
    _ = (intDot7 i j : ZMod 101) := by simp [intDot7, Matrix.mul_apply, inverse7, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot7 i j) 101]
      change (((intDot7 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue7 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective7 : Function.Injective (scaled 7).mulVec := by
  have hAB : (raw 7).map (Int.castRingHom (ZMod 101)) * inverse7 = 1 :=
    Matrix.ext fun i j => inverse_entry7 i j
  have hs : Function.Surjective (scaled 7).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 7) inverse7 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue7
#print axioms dot_residue7
#print axioms scaled_injective7
end
end RectangularH3.Case3aD9
