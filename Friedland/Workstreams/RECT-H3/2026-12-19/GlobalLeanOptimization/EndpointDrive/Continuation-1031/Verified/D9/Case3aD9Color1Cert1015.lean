import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData1 : Array (Array ℕ) := #[#[46,98,61,11,84,22,87,81,4,69,41,62,81,54,92,22,56,68],#[49,32,43,85,41,44,13,13,45,45,72,63,31,60,96,4,26,96],#[48,52,38,65,95,40,97,79,38,54,88,30,81,8,13,82,55,65],#[61,41,9,43,40,8,92,41,27,44,59,47,52,12,28,93,22,99],#[62,4,17,21,47,73,25,7,19,84,86,18,88,23,70,53,62,54],#[71,25,27,38,52,13,9,28,79,48,78,84,10,4,7,37,29,7],#[54,33,18,100,58,75,91,70,90,5,7,67,100,1,83,10,73,45],#[85,68,29,25,99,39,49,18,70,55,98,87,2,75,40,5,77,12],#[46,56,65,57,80,69,3,58,68,21,98,34,97,39,52,0,41,22],#[50,50,1,38,68,40,63,44,72,4,38,86,100,42,9,95,100,100],#[5,66,4,21,97,3,10,60,31,39,43,17,0,77,88,19,17,29],#[56,60,28,93,13,19,7,91,8,58,5,4,46,16,50,85,98,57],#[59,99,34,6,70,74,5,93,21,34,66,83,27,93,53,40,70,21],#[72,53,51,68,18,87,44,28,87,34,60,27,37,67,58,97,28,80],#[63,86,23,47,12,41,71,39,100,79,66,28,71,6,44,63,38,41],#[9,46,14,0,46,31,66,19,34,45,69,47,2,59,95,17,64,25],#[9,75,63,62,30,15,75,43,10,26,65,94,100,78,2,86,31,64],#[30,100,61,42,27,19,53,62,66,29,42,48,20,19,81,75,13,64]]
def residueData1 : Array (Array ℕ) := #[#[91,0,36,65,18,68,13,61,98,1,67,73,89,57,67,52,87,55],#[10,0,65,36,83,33,88,40,3,45,49,72,96,27,45,31,83,99],#[56,0,9,100,12,68,70,75,89,100,34,28,12,44,34,49,14,46],#[63,0,4,59,55,90,20,95,99,55,86,94,67,38,67,78,1,18],#[72,0,17,97,96,54,79,1,54,24,62,53,87,90,56,80,8,3],#[84,0,71,8,2,53,32,16,75,13,65,99,66,1,74,13,66,20],#[0,0,63,98,45,36,6,39,7,74,20,3,19,86,56,83,32,50],#[0,0,38,3,56,65,95,62,94,98,90,50,50,62,15,32,70,90],#[0,0,41,42,30,36,9,91,28,27,81,98,82,15,45,18,69,51],#[0,0,7,47,87,12,17,21,72,30,92,26,37,91,56,74,41,99],#[0,0,55,67,38,88,52,47,76,59,17,34,39,72,86,50,25,67],#[0,0,99,68,5,34,7,45,27,53,39,94,47,21,92,46,80,9],#[0,91,35,64,38,67,20,87,95,69,41,76,4,94,24,74,63,98],#[0,10,66,37,63,34,81,14,6,75,33,21,69,2,93,48,81,35],#[0,55,34,13,59,67,30,1,77,32,60,25,97,7,77,27,38,3],#[0,42,60,41,60,56,23,8,97,58,27,19,45,29,24,10,46,89],#[0,31,53,52,68,74,5,66,7,40,50,87,72,74,8,75,65,99],#[0,36,55,98,94,24,57,46,49,89,85,92,79,30,25,69,6,54]]

def invNum1 (i j : F) : ℤ := ((inverseData1[i.val]!)[j.val]! : ℕ)
def small1 (i j : F) : ℤ := ((residueData1[i.val]!)[j.val]! : ℕ)
def inverse1 : Matrix F F (ZMod 101) := fun i j => (invNum1 i j : ZMod 101)
def intDot1 (i j : F) : ℤ := ∑ k, small1 i k * invNum1 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue1 : ∀ i j : F, raw 1 i j % 101 = small1 i j := by decide +kernel
theorem dot_residue1 : ∀ i j : F, intDot1 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry1 (i j : F) :
    (((raw 1).map (Int.castRingHom (ZMod 101)) * inverse1) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 1 i k : ZMod 101) = (small1 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 1 i k) 101]
    change (((raw 1 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue1]
  calc
    _ = (intDot1 i j : ZMod 101) := by simp [intDot1, Matrix.mul_apply, inverse1, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot1 i j) 101]
      change (((intDot1 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue1 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective1 : Function.Injective (scaled 1).mulVec := by
  have hAB : (raw 1).map (Int.castRingHom (ZMod 101)) * inverse1 = 1 :=
    Matrix.ext fun i j => inverse_entry1 i j
  have hs : Function.Surjective (scaled 1).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 1) inverse1 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue1
#print axioms dot_residue1
#print axioms scaled_injective1
end
end RectangularH3.Case3aD9
