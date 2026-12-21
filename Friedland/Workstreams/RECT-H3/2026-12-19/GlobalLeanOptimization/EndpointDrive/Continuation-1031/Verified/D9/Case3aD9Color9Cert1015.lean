import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData9 : Array (Array ℕ) := #[#[17,29,39,33,2,60,6,16,79,55,22,51,84,27,54,56,31,33],#[59,82,42,32,95,10,8,95,88,82,93,13,84,2,4,31,4,89],#[22,97,9,19,79,62,56,89,44,14,64,99,46,87,39,1,65,31],#[11,80,43,22,55,18,66,24,29,41,23,69,5,22,74,59,4,99],#[95,71,38,17,70,52,1,55,4,17,83,89,40,50,9,10,18,41],#[86,42,42,6,96,47,12,63,51,42,57,20,15,75,63,27,16,30],#[36,57,9,78,49,77,34,14,15,33,65,97,37,28,44,67,54,80],#[71,89,80,0,78,7,26,57,66,38,93,91,13,43,38,32,90,12],#[48,84,92,3,43,64,49,98,72,61,14,79,5,78,69,46,85,76],#[35,73,8,93,45,6,21,31,18,84,22,87,23,0,45,14,29,88],#[93,59,14,14,90,25,63,49,15,70,86,28,18,48,82,86,16,27],#[29,53,12,81,49,80,24,54,15,100,43,79,14,75,41,34,77,96],#[17,24,81,5,19,3,42,66,35,40,85,33,9,97,49,87,37,89],#[43,58,39,90,5,89,53,60,5,4,20,30,73,72,58,71,37,50],#[99,70,83,67,75,30,17,47,40,93,79,71,72,22,70,9,37,2],#[17,69,22,5,34,79,21,93,72,71,54,89,70,50,61,70,39,43],#[69,35,80,46,50,40,66,68,60,77,32,33,46,21,40,65,1,95],#[42,54,15,90,35,7,58,44,15,38,70,37,44,79,64,44,75,89]]
def residueData9 : Array (Array ℕ) := #[#[91,0,0,36,65,18,68,13,61,1,59,67,73,89,57,67,52,87],#[10,0,0,65,36,83,33,88,40,9,34,89,59,89,38,72,13,77],#[26,0,0,37,12,67,62,82,22,100,42,34,28,12,44,34,49,14],#[24,0,0,15,88,98,57,8,50,58,86,14,61,4,27,70,25,38],#[80,0,0,95,34,87,3,56,86,38,12,35,22,63,41,22,32,68],#[41,0,0,48,4,81,7,9,33,93,62,31,72,45,23,49,22,20],#[0,91,0,63,98,45,36,6,39,74,86,20,3,19,86,56,83,32],#[0,10,0,38,3,56,65,95,62,60,41,13,55,19,91,24,46,26],#[0,83,0,90,1,16,15,100,24,27,15,81,98,82,15,45,18,69],#[0,75,0,1,41,43,48,27,27,50,74,69,62,61,62,57,3,43],#[0,34,0,40,87,66,61,88,2,85,62,21,77,77,53,41,20,61],#[0,69,0,84,34,51,75,43,36,14,51,59,50,55,79,50,39,12],#[0,0,91,35,64,38,67,20,87,69,20,41,76,4,94,24,74,63],#[0,0,10,66,37,63,34,81,14,15,80,62,13,4,29,68,69,7],#[0,0,16,50,46,18,70,64,38,32,81,60,25,97,7,77,27,38],#[0,0,40,23,68,61,22,90,68,63,36,96,22,66,2,10,55,31],#[0,0,21,11,63,49,49,24,20,97,52,38,99,80,18,32,30,98],#[0,0,81,13,49,70,47,76,57,54,33,25,21,86,84,7,8,11]]

def invNum9 (i j : F) : ℤ := ((inverseData9[i.val]!)[j.val]! : ℕ)
def small9 (i j : F) : ℤ := ((residueData9[i.val]!)[j.val]! : ℕ)
def inverse9 : Matrix F F (ZMod 101) := fun i j => (invNum9 i j : ZMod 101)
def intDot9 (i j : F) : ℤ := ∑ k, small9 i k * invNum9 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue9 : ∀ i j : F, raw 9 i j % 101 = small9 i j := by decide +kernel
theorem dot_residue9 : ∀ i j : F, intDot9 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry9 (i j : F) :
    (((raw 9).map (Int.castRingHom (ZMod 101)) * inverse9) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 9 i k : ZMod 101) = (small9 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 9 i k) 101]
    change (((raw 9 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue9]
  calc
    _ = (intDot9 i j : ZMod 101) := by simp [intDot9, Matrix.mul_apply, inverse9, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot9 i j) 101]
      change (((intDot9 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue9 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective9 : Function.Injective (scaled 9).mulVec := by
  have hAB : (raw 9).map (Int.castRingHom (ZMod 101)) * inverse9 = 1 :=
    Matrix.ext fun i j => inverse_entry9 i j
  have hs : Function.Surjective (scaled 9).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 9) inverse9 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue9
#print axioms dot_residue9
#print axioms scaled_injective9
end
end RectangularH3.Case3aD9
