import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
namespace RectangularH3.Gale.PhysicalTwoFreeMinorDec27
open Matrix
open scoped BigOperators
noncomputable section
/-- A normalized inverse is embedded back into the *actual* row labels.
This needs no disjoint private chart or assumed elimination equality. -/
def embedLeft {K H I T:Type}[CommRing K][Fintype H][DecidableEq I]
 (e:(H⊕Fin 2)≃T)(row:H→I)(L:Matrix H H K):Matrix T I K:=
 fun z a=>(e.symm z).elim (fun i=>∑h:H,if row h=a then L i h else 0) (fun _=>0)
def fixedFree {K H I T:Type}[CommRing K][Fintype H][DecidableEq (Fin 2)]
 (e:(H⊕Fin 2)≃T)(row:H→I)(L:Matrix H H K)(F:Matrix I T K)(j:Fin 2):T→K:=
 fun z=>(e.symm z).elim (fun i=>-(∑h:H,L i h*F (row h) (e (.inr j)))) (fun s=>if s=j then 1 else 0)
theorem embedded_left_at_each_original_active_pivot_row_is_its_literal_physical_row_sum
 {K H I T:Type}[CommRing K][Fintype H][Fintype I][DecidableEq I]
 (e:(H⊕Fin 2)≃T)(row:H→I)(L:Matrix H H K)(F:Matrix I T K)(i:H)(z:T):
 (embedLeft e row L*F) (e (.inl i)) z=∑h:H,L i h*F (row h) z:=by
 classical
 simp only [Matrix.mul_apply,embedLeft,Equiv.symm_apply_apply,Sum.elim_inl,Finset.sum_mul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro h _
 simp [ite_mul]
theorem a_single_two_free_original_pivot_already_supplies_the_exact_two_coordinate_row_certificate_on_all_observed_and_all_omitted_physical_rows
 {K H I T:Type}[CommRing K][Fintype H][Fintype I][DecidableEq H][DecidableEq I][DecidableEq T]
 (e:(H⊕Fin 2)≃T)(row:H→I)(L:Matrix H H K)(F:Matrix I T K)
 (pivot:L*(F.submatrix row (fun j=>e (.inl j)))=1):
 ∀x y:T,(embedLeft e row L*F) x y+
  (if y=e (.inr 0) then fixedFree e row L F 0 x else 0)+
  (if y=e (.inr 1) then fixedFree e row L F 1 x else 0)=if x=y then 1 else 0:=by
 classical
 intro x y
 obtain ⟨xi,rfl⟩:=e.surjective x
 obtain ⟨yj,rfl⟩:=e.surjective y
 rcases xi with i|i
 · rw [embedded_left_at_each_original_active_pivot_row_is_its_literal_physical_row_sum]
   rcases yj with j|j
   · have hp:∑h:H,L i h*F (row h) (e (.inl j))=(if i=j then 1 else 0):=by
      simpa only [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.one_apply] using congrFun (congrFun pivot i) j
     simpa [e.injective.eq_iff] using hp
   · fin_cases j <;> simp [fixedFree,e.injective.eq_iff]
 · have ze(z:T):(embedLeft e row L*F) (e (.inr i)) z=0:=by simp [Matrix.mul_apply,embedLeft]
   rw [ze]
   rcases yj with j|j
   · simp [e.injective.eq_iff]
   · fin_cases i <;> fin_cases j <;> simp [fixedFree,e.injective.eq_iff]
end
end RectangularH3.Gale.PhysicalTwoFreeMinorDec27
