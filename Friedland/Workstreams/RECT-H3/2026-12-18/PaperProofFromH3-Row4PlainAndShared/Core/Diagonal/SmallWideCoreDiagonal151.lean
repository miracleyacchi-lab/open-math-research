import SmallWideCoreOrderedMatrix151
import SmallWideCoreDiagonalData151
import SmallWideCoreCrossOrdered150
import Mathlib.Tactic.FinCases

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section
local instance : Fact (1 < (1009 : ℕ)) := ⟨by decide⟩

abbrev DiagRows151 := OrderedRows151 9 6 1 1 6 3

def diagRowNumber151 : DiagRows151 → Fin 75
  | .inl (i,_,d) => ⟨(i.val.val-6)*3+d.val, by have := i.val.isLt; have := d.isLt; omega⟩
  | .inr (.inl (i,_,_)) => ⟨9+i.val.val, by have := i.val.isLt; omega⟩
  | .inr (.inr (.inl (l,_))) => ⟨15+l.val,by have := l.isLt; omega⟩
  | .inr (.inr (.inr (l,i))) => ⟨21+l.val*9+i.val,by have := l.isLt; have := i.isLt; omega⟩

/-- The same source sample and its actual quotient chart in both roles. -/
def diagCoeff151 : Matrix DiagRows151 (Fin 6 × Fin 3) ℤ :=
  coreOrderedMatrix151 Xsource150 (fun l _ => Ysource150 l) (fun i _ d => Fsource150 i d)
    (fun l i d => Ysource150 l * Fsource150 i d)

/-- 18 nonzero certificate rows, selected from the literal 75 rows.
This keeps kernel replay at 18×18 rather than summing 57 zero rows. -/
def diagPivotRows151 (j : Fin 18) : DiagRows151 :=
  if h : j.val<9 then .inl (⟨⟨6+j.val/3,by omega⟩,by change 6≤6+j.val/3; omega⟩,0,⟨j.val%3,by omega⟩)
  else if h : j.val<14 then .inr (.inl (⟨⟨j.val-9,by omega⟩,by change j.val-9<6; omega⟩,0,0))
  else if h : j.val<17 then .inr (.inr (.inr (0,⟨j.val-14,by omega⟩)))
  else .inr (.inr (.inr (1,0)))

def diagPivotCoeff151 : Matrix (Fin 18) (Fin 6 × Fin 3) ℤ :=
  diagCoeff151.submatrix diagPivotRows151 id

def diagInverse151 : Matrix (Fin 18) (Fin 6 × Fin 3) (ZMod 1009) :=
  fun row col => DiagonalInv151 (diagRowNumber151 (diagPivotRows151 row)) (coreColumn150 col)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem diag_mod_certificate151 :
    diagPivotCoeff151ᵀ.map (Int.castRingHom (ZMod 1009)) * diagInverse151 = 1 := by
  ext i j
  obtain ⟨l,d⟩ := i
  revert j
  fin_cases l <;> fin_cases d <;> decide

theorem diag_raw_inj151 :
    Function.Injective (diagCoeff151.map (Int.castRingHom ℂ)).mulVec := by
  have hi := int_matrix_injective_of_mod_transpose151 (K := ℂ)
    diagPivotCoeff151 diagInverse151 diag_mod_certificate151
  intro u v he
  apply hi
  funext i
  exact congrFun he (diagPivotRows151 i)

theorem firstDiagonalOrdered_zero151 (B : Fin 6 → Fin 3 → ℂ)
    (hb : OrderedCotangent149 firstCrossBlocks150 6 true true B) : B = 0 := by
  have hinj := diag_raw_inj151
  have hm : diagCoeff151.map (Int.castRingHom ℂ) =
      actualCoreOrderedMatrix151 (k := 6) firstCrossBlocks150 true true := by
    rw [diagCoeff151,coreOrderedMatrix_map151,actualCoreOrderedMatrix151]
    simp [firstCrossBlocks150]
  have hk := ordered_mem_raw_kernel151 firstCrossBlocks150 true true B hb
  rw [← hm] at hk
  have hz : (fun t : Fin 6 × Fin 3 => B t.1 t.2) = 0 := hinj (hk.trans (Matrix.mulVec_zero _).symm)
  funext l d
  exact congrFun hz (l,d)

#print axioms firstDiagonalOrdered_zero151
end
end RectangularH3.FortyEight.SmallWide
