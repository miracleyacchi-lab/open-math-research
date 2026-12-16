import GF3Wide73940Owner12Data
import Packed3FastGeometryCore
import GF3Wide73940RadialData
import KernelBool
import FastOwnerWindows
import GF3Wide73940Owner12C0
import GF3Wide73940Owner12C1
import GF3Wide73940Owner0End
import Packed3FastGeometry
import Packed3FastRepack
import GF3WideSplit
import Seven39Owner12
import DonorForcesProjection
import OwnerSectionFromSurj
import GF3Wide73940Owner13Data
namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem relflat120 : checkFlatWindows J G S 46 99 120 23 = true := by kernel_bool_refl
theorem qArmPart0 : checkRows q A G 273 0 16 = true := by kernel_bool_refl
theorem qArmPart16 : checkRows q A G 273 16 16 = true := by kernel_bool_refl
theorem qArmPart32 : checkRows q A G 273 32 16 = true := by kernel_bool_refl
theorem qArmPart48 : checkRows q A G 273 48 16 = true := by kernel_bool_refl
theorem qArmPart64 : checkRows q A G 273 64 16 = true := by kernel_bool_refl
theorem qArmPart80 : checkRows q A G 273 80 16 = true := by kernel_bool_refl
theorem qArmPart96 : checkRows q A G 273 96 16 = true := by kernel_bool_refl
theorem qArmPart112 : checkRows q A G 273 112 16 = true := by kernel_bool_refl
theorem qArmPart128 : checkRows q A G 273 128 15 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner12

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem zero0 : checkRows H G Zero 143 0 40 = true := by kernel_bool_refl
theorem zero40 : checkRows H G Zero 143 40 40 = true := by kernel_bool_refl
theorem zero80 : checkRows H G Zero 143 80 19 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner12

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem full0 : checkRows J B I143 145 0 40 = true := by kernel_bool_refl
theorem full40 : checkRows J B I143 145 40 40 = true := by kernel_bool_refl
theorem full80 : checkRows J B I143 145 80 40 = true := by kernel_bool_refl
theorem full120 : checkRows J B I143 145 120 23 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner12

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem id1430 : checkId I143 0 40 = true := by kernel_bool_refl
theorem id14340 : checkId I143 40 40 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner12

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem id14380 : checkId I143 80 40 = true := by kernel_bool_refl
theorem id143120 : checkId I143 120 23 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner12

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem link_arm : matrix A 273 46 = GF3Wide.arm (matrix x 130 7) (matrix y 130 39) (⟨12, by decide⟩ : Fin 130) := by
  apply arm_eq (X := x) (Y := y) (A := A) (a := 7) (b := 39) (⟨12, by decide⟩ : Fin 130)
  intro i j
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedRel relarm0 (by omega) h0 j.isLt
  by_cases h40 : i.val < 80
  · exact checkedRel relarm40 (by omega) h40 j.isLt
  by_cases h80 : i.val < 120
  · exact checkedRel relarm80 (by omega) h80 j.isLt
  by_cases h120 : i.val < 160
  · exact checkedRel relarm120 (by omega) h120 j.isLt
  by_cases h160 : i.val < 200
  · exact checkedRel relarm160 (by omega) h160 j.isLt
  by_cases h200 : i.val < 240
  · exact checkedOwnerArmWindow relarm200 (by omega) h200 i.isLt
  exact checkedOwnerArmWindow relarm240 (by omega) (by omega) i.isLt

theorem link_flat : matrix J 143 145 = GF3Wide.flatCols (matrix G 143 46) (matrix S 143 99) := by
  apply flat_eq (A := G) (B := S) (C := J) (m := 143) (n := 46) (k := 99)
  intro i j
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedFlatWindows relflat0 (by omega) h0 j.isLt
  by_cases h40 : i.val < 80
  · exact checkedFlatWindows relflat40 (by omega) h40 j.isLt
  by_cases h80 : i.val < 120
  · exact checkedFlatWindows relflat80 (by omega) h80 j.isLt
  exact checkedFlatWindows relflat120 (by omega) (by omega) j.isLt

theorem raw_qArm : matrix q 143 273 * matrix A 273 46 = matrix G 143 46 := by
  apply mul_of_rows
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 16
  · exact checkedRows qArmPart0 (by omega) h0
  by_cases h16 : i.val < 32
  · exact checkedRows qArmPart16 (by omega) h16
  by_cases h32 : i.val < 48
  · exact checkedRows qArmPart32 (by omega) h32
  by_cases h48 : i.val < 64
  · exact checkedRows qArmPart48 (by omega) h48
  by_cases h64 : i.val < 80
  · exact checkedRows qArmPart64 (by omega) h64
  by_cases h80 : i.val < 96
  · exact checkedRows qArmPart80 (by omega) h80
  by_cases h96 : i.val < 112
  · exact checkedRows qArmPart96 (by omega) h96
  by_cases h112 : i.val < 128
  · exact checkedRows qArmPart112 (by omega) h112
  exact checkedRows qArmPart128 (by omega) (by omega)

theorem raw_zero : matrix H 99 143 * matrix G 143 46 = matrix Zero 99 46 := by
  apply mul_of_rows
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedRows zero0 (by omega) h0 
  by_cases h40 : i.val < 80
  · exact checkedRows zero40 (by omega) h40 
  exact checkedRows zero80 (by omega) (by omega) 


theorem raw_full : matrix J 143 145 * matrix B 145 143 = matrix I143 143 143 := by
  apply mul_of_rows
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedRows full0 (by omega) h0 
  by_cases h40 : i.val < 80
  · exact checkedRows full40 (by omega) h40 
  by_cases h80 : i.val < 120
  · exact checkedRows full80 (by omega) h80 
  exact checkedRows full120 (by omega) (by omega) 


theorem link_id143 : matrix I143 143 143 = 1 := by
  apply matrix_one
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedId id1430 (by omega) h0 
  by_cases h40 : i.val < 80
  · exact checkedId id14340 (by omega) h40 
  by_cases h80 : i.val < 120
  · exact checkedId id14380 (by omega) h80 
  exact checkedId id143120 (by omega) (by omega) 
theorem actual_project : Packed3Big.matrix R.q 143 273 *
    GF3Wide.arm (Packed3Big.matrix R.x 130 7) (Packed3Big.matrix R.y 130 39)
    (⟨12, by decide⟩ : Fin 130) = matrix G 143 46 := by
  rw [← GF3Wide73940Owner0.link_q, ← GF3Wide73940Owner0.link_x, ← GF3Wide73940Owner0.link_y, ← link_arm, raw_qArm]

theorem owner_zero : matrix H 99 143 * matrix G 143 46 = 0 := by
  rw [raw_zero]
  ext i j
  simp [Zero, matrix, row, Packed3Big.Tree.at, Ternary.digit, Ternary.trit]


theorem owner_full :
    GF3Wide.flatCols (matrix G 143 46) (matrix S 143 99) * matrix B 145 143 = 1 := by
  rw [← link_flat, raw_full, link_id143]

#print axioms actual_project
#print axioms owner_zero
#print axioms owner_full
end RectangularH3.Packed3Fast.GF3Wide73940Owner12
namespace RectangularH3.Packed3Fast.GF3Wide73940Owner12
open GF3Wide
theorem actual_weak_owner12 :
    ∃ (S₁ : Mat 143 99) (B₁ : Mat 145 143),
      matrix H 99 143 *
        (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.q 143 273 *
         GF3Wide.arm (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.x 130 7)
           (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.y 130 39) (⟨12,by decide⟩ : Fin 130)) = 0 ∧
      flatCols
        (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.q 143 273 *
         GF3Wide.arm (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.x 130 7)
           (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.y 130 39) (⟨12,by decide⟩ : Fin 130)) S₁ * B₁ = 1 := by
  rw [actual_project]
  exact ⟨matrix S 143 99,matrix B 145 143,owner_zero,owner_full⟩
#print axioms actual_weak_owner12
end RectangularH3.Packed3Fast.GF3Wide73940Owner12

namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

def WeakOwner (H : Contacts) (k : Fin 40) : Prop :=
  ∃ (S : Mat 143 99) (B : Mat 145 143),
    H k * G (finSumFinEquiv (.inl k : Fin 40 ⊕ Fin 90)) = 0 ∧
    flatCols (G (finSumFinEquiv (.inl k : Fin 40 ⊕ Fin 90))) S * B = 1

theorem upgrade_owner (H : Contacts) (k : Fin 40) (h : WeakOwner H k)
    (hH : Function.Surjective (H k).mulVec) : Owner H k := by
  obtain ⟨S,B,hA,hB⟩ := h
  obtain ⟨T,C,hT,hC⟩ := section_from_surj_and_full _ _ S B hA hB hH
  exact ⟨T,C,hA,hT,hC⟩

theorem full_incidence_after_five (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g)) :
    Function.Surjective (N (grouped (insert5 rest))).mulVec := by
  apply all_blocks
  intro g
  by_cases hg : g.val<5
  · exact first5 rest ⟨g.val,hg⟩
  · have he : insert5 rest g = rest g := by
      fin_cases g <;> first | rfl | exact False.elim (hg (by decide))
    rw [he]
    exact hw g (by omega)

/-- The 28 remaining owners need no separate section-identity multiplication. -/
theorem terminal_5_12_weak (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g))
    (ho : ∀ k : Fin 40, 12 ≤ k.val → WeakOwner (grouped (insert5 rest)) k) :
    GridSpan 7 39 40 130 := by
  apply terminal_5_12 rest hw
  intro k hk
  have hD := full_incidence_after_five rest hw
  apply upgrade_owner _ k (ho k hk)
  exact donor_forces_H_surjective (a:=7) (b:=39) Z _ G finSumFinEquiv hD k

#print axioms terminal_5_12_weak
end RectangularH3.Packed3Fast.Seven39
namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

theorem owner12_actual_here (rest : Fin 10 → Contacts) :
    WeakOwner (grouped (insert5 rest)) 12 :=
  GF3Wide73940Owner12.actual_weak_owner12

theorem terminal_5_13_weak (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g))
    (ho : ∀ k : Fin 40, 13 ≤ k.val → WeakOwner (grouped (insert5 rest)) k) :
    GridSpan 7 39 40 130 := by
  apply terminal_5_12_weak rest hw
  intro k hk
  by_cases hg : 13 ≤ k.val
  · exact ho k hg
  · have h : k = 12 := Fin.ext (by omega)
    rw [h]
    exact owner12_actual_here rest

#print axioms owner12_actual_here
#print axioms terminal_5_13_weak
end RectangularH3.Packed3Fast.Seven39

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem relarm0 : verifyOwnerArmWindow A x y 13 0 40 = true := by kernel_bool_refl
theorem relarm40 : verifyOwnerArmWindow A x y 13 40 40 = true := by kernel_bool_refl
theorem relarm80 : verifyOwnerArmWindow A x y 13 80 40 = true := by kernel_bool_refl
theorem relarm120 : verifyOwnerArmWindow A x y 13 120 40 = true := by kernel_bool_refl
theorem relarm160 : verifyOwnerArmWindow A x y 13 160 40 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner13

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem relarm200 : verifyOwnerArmWindow A x y 13 200 40 = true := by kernel_bool_refl
theorem relarm240 : verifyOwnerArmWindow A x y 13 240 33 = true := by kernel_bool_refl
theorem relflat0 : checkFlatWindows J G S 46 99 0 40 = true := by kernel_bool_refl
theorem relflat40 : checkFlatWindows J G S 46 99 40 40 = true := by kernel_bool_refl
theorem relflat80 : checkFlatWindows J G S 46 99 80 40 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner13

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem relflat120 : checkFlatWindows J G S 46 99 120 23 = true := by kernel_bool_refl
theorem qArmPart0 : checkRows q A G 273 0 16 = true := by kernel_bool_refl
theorem qArmPart16 : checkRows q A G 273 16 16 = true := by kernel_bool_refl
theorem qArmPart32 : checkRows q A G 273 32 16 = true := by kernel_bool_refl
theorem qArmPart48 : checkRows q A G 273 48 16 = true := by kernel_bool_refl
theorem qArmPart64 : checkRows q A G 273 64 16 = true := by kernel_bool_refl
theorem qArmPart80 : checkRows q A G 273 80 16 = true := by kernel_bool_refl
theorem qArmPart96 : checkRows q A G 273 96 16 = true := by kernel_bool_refl
theorem qArmPart112 : checkRows q A G 273 112 16 = true := by kernel_bool_refl
theorem qArmPart128 : checkRows q A G 273 128 15 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner13

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem zero0 : checkRows H G Zero 143 0 40 = true := by kernel_bool_refl
theorem zero40 : checkRows H G Zero 143 40 40 = true := by kernel_bool_refl
theorem zero80 : checkRows H G Zero 143 80 19 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner13

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem full0 : checkRows J B I143 145 0 40 = true := by kernel_bool_refl
theorem full40 : checkRows J B I143 145 40 40 = true := by kernel_bool_refl
theorem full80 : checkRows J B I143 145 80 40 = true := by kernel_bool_refl
theorem full120 : checkRows J B I143 145 120 23 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner13

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem id1430 : checkId I143 0 40 = true := by kernel_bool_refl
theorem id14340 : checkId I143 40 40 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner13

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem id14380 : checkId I143 80 40 = true := by kernel_bool_refl
theorem id143120 : checkId I143 120 23 = true := by kernel_bool_refl
end RectangularH3.Packed3Fast.GF3Wide73940Owner13

namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
local notation "R.x" => Packed3Big.GF3Wide73940Radial.x
local notation "R.y" => Packed3Big.GF3Wide73940Radial.y
local notation "R.q" => Packed3Big.GF3Wide73940Radial.q
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
theorem link_arm : matrix A 273 46 = GF3Wide.arm (matrix x 130 7) (matrix y 130 39) (⟨13, by decide⟩ : Fin 130) := by
  apply arm_eq (X := x) (Y := y) (A := A) (a := 7) (b := 39) (⟨13, by decide⟩ : Fin 130)
  intro i j
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedOwnerArmWindow relarm0 (by omega) h0 i.isLt
  by_cases h40 : i.val < 80
  · exact checkedOwnerArmWindow relarm40 (by omega) h40 i.isLt
  by_cases h80 : i.val < 120
  · exact checkedOwnerArmWindow relarm80 (by omega) h80 i.isLt
  by_cases h120 : i.val < 160
  · exact checkedOwnerArmWindow relarm120 (by omega) h120 i.isLt
  by_cases h160 : i.val < 200
  · exact checkedOwnerArmWindow relarm160 (by omega) h160 i.isLt
  by_cases h200 : i.val < 240
  · exact checkedOwnerArmWindow relarm200 (by omega) h200 i.isLt
  exact checkedOwnerArmWindow relarm240 (by omega) (by omega) i.isLt

theorem link_flat : matrix J 143 145 = GF3Wide.flatCols (matrix G 143 46) (matrix S 143 99) := by
  apply flat_eq (A := G) (B := S) (C := J) (m := 143) (n := 46) (k := 99)
  intro i j
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedFlatWindows relflat0 (by omega) h0 j.isLt
  by_cases h40 : i.val < 80
  · exact checkedFlatWindows relflat40 (by omega) h40 j.isLt
  by_cases h80 : i.val < 120
  · exact checkedFlatWindows relflat80 (by omega) h80 j.isLt
  exact checkedFlatWindows relflat120 (by omega) (by omega) j.isLt

theorem raw_qArm : matrix q 143 273 * matrix A 273 46 = matrix G 143 46 := by
  apply mul_of_rows
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 16
  · exact checkedRows qArmPart0 (by omega) h0
  by_cases h16 : i.val < 32
  · exact checkedRows qArmPart16 (by omega) h16
  by_cases h32 : i.val < 48
  · exact checkedRows qArmPart32 (by omega) h32
  by_cases h48 : i.val < 64
  · exact checkedRows qArmPart48 (by omega) h48
  by_cases h64 : i.val < 80
  · exact checkedRows qArmPart64 (by omega) h64
  by_cases h80 : i.val < 96
  · exact checkedRows qArmPart80 (by omega) h80
  by_cases h96 : i.val < 112
  · exact checkedRows qArmPart96 (by omega) h96
  by_cases h112 : i.val < 128
  · exact checkedRows qArmPart112 (by omega) h112
  exact checkedRows qArmPart128 (by omega) (by omega)

theorem raw_zero : matrix H 99 143 * matrix G 143 46 = matrix Zero 99 46 := by
  apply mul_of_rows
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedRows zero0 (by omega) h0 
  by_cases h40 : i.val < 80
  · exact checkedRows zero40 (by omega) h40 
  exact checkedRows zero80 (by omega) (by omega) 


theorem raw_full : matrix J 143 145 * matrix B 145 143 = matrix I143 143 143 := by
  apply mul_of_rows
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedRows full0 (by omega) h0 
  by_cases h40 : i.val < 80
  · exact checkedRows full40 (by omega) h40 
  by_cases h80 : i.val < 120
  · exact checkedRows full80 (by omega) h80 
  exact checkedRows full120 (by omega) (by omega) 


theorem link_id143 : matrix I143 143 143 = 1 := by
  apply matrix_one
  intro i
  have hi := i.isLt
  by_cases h0 : i.val < 40
  · exact checkedId id1430 (by omega) h0 
  by_cases h40 : i.val < 80
  · exact checkedId id14340 (by omega) h40 
  by_cases h80 : i.val < 120
  · exact checkedId id14380 (by omega) h80 
  exact checkedId id143120 (by omega) (by omega) 
theorem actual_project : Packed3Big.matrix R.q 143 273 *
    GF3Wide.arm (Packed3Big.matrix R.x 130 7) (Packed3Big.matrix R.y 130 39)
    (⟨13, by decide⟩ : Fin 130) = matrix G 143 46 := by
  rw [← GF3Wide73940Owner0.link_q, ← GF3Wide73940Owner0.link_x, ← GF3Wide73940Owner0.link_y, ← link_arm, raw_qArm]

theorem owner_zero : matrix H 99 143 * matrix G 143 46 = 0 := by
  rw [raw_zero]
  ext i j
  simp [Zero, matrix, row, Packed3Big.Tree.at, Ternary.digit, Ternary.trit]


theorem owner_full :
    GF3Wide.flatCols (matrix G 143 46) (matrix S 143 99) * matrix B 145 143 = 1 := by
  rw [← link_flat, raw_full, link_id143]

#print axioms actual_project
#print axioms owner_zero
#print axioms owner_full
end RectangularH3.Packed3Fast.GF3Wide73940Owner13
namespace RectangularH3.Packed3Fast.GF3Wide73940Owner13
open GF3Wide
theorem actual_weak_owner13 :
    ∃ (S₁ : Mat 143 99) (B₁ : Mat 145 143),
      matrix H 99 143 *
        (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.q 143 273 *
         GF3Wide.arm (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.x 130 7)
           (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.y 130 39) (⟨13,by decide⟩ : Fin 130)) = 0 ∧
      flatCols
        (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.q 143 273 *
         GF3Wide.arm (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.x 130 7)
           (Packed3Big.matrix Packed3Big.GF3Wide73940Radial.y 130 39) (⟨13,by decide⟩ : Fin 130)) S₁ * B₁ = 1 := by
  rw [actual_project]
  exact ⟨matrix S 143 99,matrix B 145 143,owner_zero,owner_full⟩
#print axioms actual_weak_owner13
end RectangularH3.Packed3Fast.GF3Wide73940Owner13
namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide

theorem owner13_actual_here (rest : Fin 10 → Contacts) :
    WeakOwner (grouped (insert5 rest)) 13 :=
  GF3Wide73940Owner13.actual_weak_owner13

theorem terminal_5_14_weak (rest : Fin 10 → Contacts)
    (hw : ∀ g : Fin 10, 5 ≤ g.val → Checked g (rest g))
    (ho : ∀ k : Fin 40, 14 ≤ k.val → WeakOwner (grouped (insert5 rest)) k) :
    GridSpan 7 39 40 130 := by
  apply terminal_5_13_weak rest hw
  intro k hk
  by_cases hg : 14 ≤ k.val
  · exact ho k hg
  · have h : k = 13 := Fin.ext (by omega)
    rw [h]
    exact owner13_actual_here rest

#print axioms owner13_actual_here
#print axioms terminal_5_14_weak
end RectangularH3.Packed3Fast.Seven39
