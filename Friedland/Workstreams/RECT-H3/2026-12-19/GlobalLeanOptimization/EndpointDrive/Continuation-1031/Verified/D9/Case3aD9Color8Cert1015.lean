import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData8 : Array (Array ℕ) := #[#[74,13,62,36,68,49,0,25,72,61,24,86,71,63,16,29,79,94],#[81,79,74,87,18,64,42,47,46,37,100,92,50,38,64,59,97,9],#[68,8,87,24,67,85,47,92,33,83,26,20,38,64,95,73,66,36],#[25,29,46,95,61,64,13,94,72,92,34,35,47,34,70,55,79,91],#[33,37,47,57,19,56,92,71,23,3,36,82,93,12,40,88,8,25],#[43,69,34,93,95,27,34,23,40,86,66,86,29,92,0,53,38,67],#[47,96,84,78,22,48,56,32,58,81,39,0,97,93,59,85,86,83],#[98,65,6,88,88,2,74,94,100,24,7,9,55,85,33,62,49,28],#[80,80,48,21,34,11,19,82,97,52,5,82,9,15,96,82,84,29],#[76,67,42,4,12,2,38,12,7,60,99,60,79,27,99,44,7,17],#[18,52,60,62,42,9,7,9,22,49,12,8,2,12,83,29,5,95],#[61,14,2,64,17,26,13,32,98,55,6,83,35,25,69,90,88,80],#[36,23,10,6,23,73,36,6,45,61,9,6,72,19,49,66,14,53],#[4,0,66,45,58,94,47,15,97,52,36,62,29,93,70,36,60,45],#[57,85,71,25,35,93,13,17,56,29,66,63,45,31,48,92,32,54],#[98,14,51,30,78,73,10,60,50,98,79,46,1,56,99,95,6,37],#[19,5,96,67,52,75,61,62,45,62,35,71,72,14,75,97,33,24],#[54,21,68,79,51,74,12,56,14,0,10,74,28,56,35,68,93,37]]
def residueData8 : Array (Array ℕ) := #[#[91,0,0,36,65,18,68,13,98,1,59,67,73,89,57,67,52,55],#[10,0,0,65,36,83,33,88,3,4,3,50,73,93,10,42,17,96],#[83,0,0,89,68,58,56,8,67,100,42,34,28,12,44,34,49,46],#[75,0,0,13,6,24,3,9,53,22,47,38,43,90,49,73,32,51],#[34,0,0,67,28,81,21,68,80,43,67,70,46,2,76,49,36,72],#[69,0,0,97,40,88,16,12,31,37,68,73,4,43,4,40,70,82],#[0,91,0,63,98,45,36,6,7,74,86,20,3,19,86,56,83,50],#[0,10,0,38,3,56,65,95,94,94,66,30,3,80,8,14,99,23],#[0,16,0,80,73,44,95,27,12,27,15,81,98,82,15,45,18,51],#[0,40,0,48,51,60,61,43,11,12,24,43,100,9,19,58,20,28],#[0,21,0,92,36,51,23,78,49,51,60,42,60,81,81,50,73,93],#[0,81,0,94,37,18,56,91,96,11,82,64,14,75,84,47,69,47],#[0,0,91,35,64,38,67,20,95,69,20,41,76,4,94,24,74,98],#[0,0,10,66,37,63,34,81,6,74,13,11,76,70,98,6,98,37],#[0,0,29,22,25,100,73,90,33,32,81,60,25,97,7,77,27,3],#[0,0,80,94,23,17,49,76,5,3,69,73,42,71,56,97,30,67],#[0,0,69,96,40,70,40,58,59,38,21,76,5,33,58,7,59,53],#[0,0,54,41,86,96,93,34,62,28,59,10,18,53,19,49,53,80]]

def invNum8 (i j : F) : ℤ := ((inverseData8[i.val]!)[j.val]! : ℕ)
def small8 (i j : F) : ℤ := ((residueData8[i.val]!)[j.val]! : ℕ)
def inverse8 : Matrix F F (ZMod 101) := fun i j => (invNum8 i j : ZMod 101)
def intDot8 (i j : F) : ℤ := ∑ k, small8 i k * invNum8 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue8 : ∀ i j : F, raw 8 i j % 101 = small8 i j := by decide +kernel
theorem dot_residue8 : ∀ i j : F, intDot8 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry8 (i j : F) :
    (((raw 8).map (Int.castRingHom (ZMod 101)) * inverse8) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 8 i k : ZMod 101) = (small8 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 8 i k) 101]
    change (((raw 8 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue8]
  calc
    _ = (intDot8 i j : ZMod 101) := by simp [intDot8, Matrix.mul_apply, inverse8, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot8 i j) 101]
      change (((intDot8 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue8 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective8 : Function.Injective (scaled 8).mulVec := by
  have hAB : (raw 8).map (Int.castRingHom (ZMod 101)) * inverse8 = 1 :=
    Matrix.ext fun i j => inverse_entry8 i j
  have hs : Function.Surjective (scaled 8).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 8) inverse8 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue8
#print axioms dot_residue8
#print axioms scaled_injective8
end
end RectangularH3.Case3aD9
