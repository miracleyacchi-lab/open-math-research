import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData4 : Array (Array ℕ) := #[#[54,17,39,20,8,10,52,92,70,38,31,23,53,90,87,51,49,44],#[3,95,17,1,83,27,86,21,24,98,40,54,42,2,4,84,70,24],#[86,36,30,36,76,97,95,3,29,20,70,85,42,59,79,88,29,93],#[16,73,59,7,8,69,76,14,5,32,2,1,2,72,92,37,61,40],#[59,58,2,37,42,8,30,42,9,48,37,63,54,17,49,76,52,18],#[83,49,22,80,91,69,12,35,4,73,4,68,91,74,3,18,73,39],#[59,91,99,25,31,35,32,2,38,91,17,81,52,72,43,16,91,33],#[82,44,79,7,20,1,76,36,18,65,7,74,15,23,2,85,11,85],#[19,19,37,19,56,92,2,39,9,61,14,80,74,29,50,17,84,19],#[95,36,87,14,1,64,95,33,97,68,34,48,85,53,89,40,34,18],#[52,87,40,8,51,5,28,62,60,2,77,67,16,39,98,10,60,15],#[62,32,36,41,49,92,23,18,62,83,49,4,79,29,95,61,47,51],#[13,76,52,74,23,60,73,76,73,28,79,73,87,11,73,34,41,62],#[70,52,50,56,33,31,56,34,56,23,75,52,89,47,45,19,6,25],#[24,47,90,92,77,1,86,19,39,99,89,64,46,5,1,3,25,54],#[65,54,14,34,55,94,55,77,81,78,47,53,83,32,69,83,20,87],#[60,74,83,30,95,48,85,86,63,22,89,28,76,87,93,80,35,58],#[85,72,11,60,0,85,15,74,90,47,88,77,60,19,72,60,61,19]]
def residueData4 : Array (Array ℕ) := #[#[91,0,0,36,18,68,13,61,98,1,59,67,73,57,67,52,87,55],#[10,0,0,65,83,33,88,40,3,68,83,42,53,4,73,89,4,49],#[75,0,0,61,2,17,20,7,98,100,42,34,28,44,34,49,14,46],#[69,0,0,56,86,30,32,91,100,43,33,73,76,40,42,80,58,55],#[19,0,0,64,25,77,80,56,60,84,45,49,35,3,86,27,47,52],#[56,0,0,41,16,78,42,18,14,89,13,40,40,96,12,17,60,11],#[0,91,0,63,45,36,6,39,7,74,86,20,3,86,56,83,32,50],#[0,10,0,38,56,65,95,62,94,83,8,5,34,84,58,43,63,17],#[0,80,0,31,5,9,17,26,7,27,15,81,98,15,45,18,69,51],#[0,54,0,98,13,4,7,35,36,51,19,64,64,32,14,50,55,50],#[0,56,0,11,12,17,68,6,62,55,81,90,72,63,96,80,8,84],#[0,97,0,97,40,71,66,38,1,21,84,24,39,97,4,99,36,10],#[0,0,91,35,38,67,20,87,95,69,20,41,76,94,24,74,63,98],#[0,0,10,66,63,34,81,14,6,46,23,86,87,19,97,14,83,1],#[0,0,69,6,94,42,23,58,95,32,81,60,25,7,77,27,38,3],#[0,0,56,32,2,86,57,47,99,38,42,10,39,89,6,75,42,98],#[0,0,89,51,64,12,92,60,19,39,94,33,6,90,70,19,41,100],#[0,0,63,9,45,62,18,77,28,81,90,29,79,52,45,98,33,60]]

def invNum4 (i j : F) : ℤ := ((inverseData4[i.val]!)[j.val]! : ℕ)
def small4 (i j : F) : ℤ := ((residueData4[i.val]!)[j.val]! : ℕ)
def inverse4 : Matrix F F (ZMod 101) := fun i j => (invNum4 i j : ZMod 101)
def intDot4 (i j : F) : ℤ := ∑ k, small4 i k * invNum4 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue4 : ∀ i j : F, raw 4 i j % 101 = small4 i j := by decide +kernel
theorem dot_residue4 : ∀ i j : F, intDot4 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry4 (i j : F) :
    (((raw 4).map (Int.castRingHom (ZMod 101)) * inverse4) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 4 i k : ZMod 101) = (small4 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 4 i k) 101]
    change (((raw 4 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue4]
  calc
    _ = (intDot4 i j : ZMod 101) := by simp [intDot4, Matrix.mul_apply, inverse4, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot4 i j) 101]
      change (((intDot4 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue4 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective4 : Function.Injective (scaled 4).mulVec := by
  have hAB : (raw 4).map (Int.castRingHom (ZMod 101)) * inverse4 = 1 :=
    Matrix.ext fun i j => inverse_entry4 i j
  have hs : Function.Surjective (scaled 4).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 4) inverse4 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue4
#print axioms dot_residue4
#print axioms scaled_injective4
end
end RectangularH3.Case3aD9
