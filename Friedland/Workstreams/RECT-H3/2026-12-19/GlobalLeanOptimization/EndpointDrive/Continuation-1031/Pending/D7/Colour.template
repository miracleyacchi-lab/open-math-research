import Case3aD9Chart1015

namespace RectangularH3.Case3aD9
open Matrix
noncomputable section

local instance : Fact (1 < 101) := ⟨by decide⟩

def inverseData0 : Array (Array ℕ) := #[#[4,13,39,35,75,28,71,7,82,82,38,98,18,37,2,78,4,78],#[14,68,19,43,59,58,77,16,33,12,28,21,40,50,48,15,31,47],#[68,98,45,85,75,90,76,65,39,19,24,83,69,13,60,39,49,34],#[55,77,92,73,69,99,81,56,91,91,19,54,9,48,2,50,18,38],#[25,32,40,95,91,33,95,31,17,23,19,44,31,65,84,8,78,97],#[5,47,24,92,18,28,40,90,31,65,40,95,43,79,7,27,26,21],#[9,61,89,44,45,64,95,85,58,23,55,56,36,93,3,41,95,12],#[6,23,29,6,33,62,10,100,27,1,76,100,0,33,64,43,70,25],#[22,56,67,51,41,44,22,13,95,81,54,39,33,20,44,37,56,52],#[75,87,51,77,56,87,44,21,86,47,57,32,68,96,14,42,98,25],#[77,7,48,24,46,51,19,39,77,47,23,21,91,67,66,17,43,18],#[78,58,76,9,14,92,82,43,90,38,49,87,34,35,86,57,25,43],#[3,20,44,64,66,20,35,71,80,53,84,31,59,31,58,11,27,24],#[71,0,71,100,24,37,50,94,31,33,34,55,74,73,4,55,65,23],#[100,69,85,83,36,24,23,11,42,59,70,85,85,92,22,3,93,21],#[97,2,5,97,66,37,24,50,13,78,45,62,15,85,88,76,22,66],#[92,59,91,5,52,58,48,91,96,92,96,61,40,80,91,26,19,7],#[88,100,95,12,52,34,16,89,13,60,46,27,45,8,48,99,0,72]]
def residueData0 : Array (Array ℕ) := #[#[0,0,36,65,18,68,13,61,98,59,67,73,89,57,67,52,87,55],#[0,0,65,36,83,33,88,40,3,13,73,22,90,82,38,38,96,59],#[0,0,1,77,18,1,64,42,74,42,34,28,12,44,34,49,14,46],#[0,0,42,92,6,58,7,7,71,29,42,89,93,57,50,54,45,91],#[0,0,4,10,44,17,83,13,42,35,86,1,98,19,72,28,58,45],#[0,0,93,97,17,12,15,91,48,9,12,53,37,72,42,29,50,38],#[91,0,63,98,45,36,6,39,7,86,20,3,19,86,56,83,32,50],#[10,0,38,3,56,65,95,62,94,84,64,77,9,5,80,49,98,72],#[55,0,27,99,45,54,14,55,63,15,81,98,82,15,45,18,69,51],#[42,0,23,75,15,1,11,26,70,32,5,59,80,86,84,59,27,46],#[31,0,7,85,9,9,15,5,3,63,92,54,30,96,24,68,55,96],#[36,0,87,67,93,42,38,35,90,97,88,34,34,98,14,56,30,7],#[0,91,35,64,38,67,20,87,95,20,41,76,4,94,24,74,63,98],#[0,10,66,37,63,34,81,14,6,90,10,99,71,36,92,23,73,28],#[0,48,15,9,38,50,13,45,47,81,60,25,97,7,77,27,38,3],#[0,55,24,16,80,72,3,58,41,92,86,47,70,94,36,38,50,74],#[0,57,60,72,48,42,50,50,84,17,27,55,1,65,68,1,42,71],#[0,42,82,52,92,95,93,47,96,39,39,87,55,39,6,84,78,42]]

def invNum0 (i j : F) : ℤ := ((inverseData0[i.val]!)[j.val]! : ℕ)
def small0 (i j : F) : ℤ := ((residueData0[i.val]!)[j.val]! : ℕ)
def inverse0 : Matrix F F (ZMod 101) := fun i j => (invNum0 i j : ZMod 101)
def intDot0 (i j : F) : ℤ := ∑ k, small0 i k * invNum0 k j

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem raw_residue0 : ∀ i j : F, raw 0 i j % 101 = small0 i j := by decide +kernel
theorem dot_residue0 : ∀ i j : F, intDot0 i j % 101 = if i=j then (1 : ℤ) else 0 := by decide +kernel

theorem inverse_entry0 (i j : F) :
    (((raw 0).map (Int.castRingHom (ZMod 101)) * inverse0) i j) =
      (1 : Matrix F F (ZMod 101)) i j := by
  have hr (k : F) : (raw 0 i k : ZMod 101) = (small0 i k : ZMod 101) := by
    rw [← ZMod.intCast_mod (raw 0 i k) 101]
    change (((raw 0 i k)%101 : ℤ) : ZMod 101) = _
    rw [raw_residue0]
  calc
    _ = (intDot0 i j : ZMod 101) := by simp [intDot0, Matrix.mul_apply, inverse0, hr]
    _ = (1 : Matrix F F (ZMod 101)) i j := by
      rw [← ZMod.intCast_mod (intDot0 i j) 101]
      change (((intDot0 i j)%101 : ℤ) : ZMod 101) = _
      rw [dot_residue0 i j, Matrix.one_apply]
      by_cases h : i=j <;> simp [h]

theorem scaled_injective0 : Function.Injective (scaled 0).mulVec := by
  have hAB : (raw 0).map (Int.castRingHom (ZMod 101)) * inverse0 = 1 :=
    Matrix.ext fun i j => inverse_entry0 i j
  have hs : Function.Surjective (scaled 0).mulVec :=
    int_matrix_surjective_of_mod_rightInverse (F := ℂ) (raw 0) inverse0 hAB
  exact Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)

#print axioms raw_residue0
#print axioms dot_residue0
#print axioms scaled_injective0
end
end RectangularH3.Case3aD9
