import FAV24IncidenceLocalRelationV2_2039
import Mathlib.LinearAlgebra.Vandermonde
open Matrix
namespace RectangularH3.FA2039S
noncomputable section

def incPowerMatrix {n:Nat} (s:Fin n→ℂ) : Matrix (Fin n) (Fin n) ℂ :=
 (Matrix.vandermonde s).transpose

@[simp] theorem incPowerMatrix_read {n:Nat} (s:Fin n→ℂ) (i j:Fin n) :
 incPowerMatrix s i j=(s j)^i.val := rfl

theorem incPowerMatrix_unit {n:Nat} (s:Fin n→ℂ) (hs:Function.Injective s) :
 IsUnit (incPowerMatrix s) := by
 apply (Matrix.isUnit_iff_isUnit_det _).mpr
 apply isUnit_iff_ne_zero.mpr
 rw [incPowerMatrix, Matrix.det_transpose]
 exact Matrix.det_vandermonde_ne_zero_iff.mpr hs

theorem incPowerMatrix_kernel {n:Nat} (s:Fin n→ℂ) (hs:Function.Injective s)
 (x:Fin n→ℂ) (hx:∀p:Fin n,(∑j:Fin n,(s j)^p.val*x j)=0) : x=0 := by
 have hi:=Matrix.mulVec_injective_iff_isUnit.mpr (incPowerMatrix_unit s hs)
 apply hi
 rw [Matrix.mulVec_zero]
 funext p
 exact hx p

theorem incPowerMatrix_solve {n:Nat} (s:Fin n→ℂ) (hs:Function.Injective s)
 (z:Fin n→ℂ) :
 ∃x:Fin n→ℂ,∀p:Fin n,(∑j:Fin n,(s j)^p.val*x j)=z p := by
 obtain ⟨x,hx⟩:= (Matrix.mulVec_surjective_iff_isUnit.mpr (incPowerMatrix_unit s hs)) z
 exact ⟨x,fun p=>congrFun hx p⟩

#print axioms incPowerMatrix_unit
#print axioms incPowerMatrix_kernel
#print axioms incPowerMatrix_solve
end
end RectangularH3.FA2039S
