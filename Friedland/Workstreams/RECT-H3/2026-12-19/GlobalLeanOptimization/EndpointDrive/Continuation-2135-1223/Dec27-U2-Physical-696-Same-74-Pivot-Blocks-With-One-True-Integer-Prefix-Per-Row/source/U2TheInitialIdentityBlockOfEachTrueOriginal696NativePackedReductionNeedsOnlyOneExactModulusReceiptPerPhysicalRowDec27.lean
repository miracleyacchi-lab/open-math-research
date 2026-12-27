import U2AllLiteralSparseNativeF1009RowProductsCanBeAuditedInOneExactIntegerWordPerPhysicalRowWithoutRecheckingTheFullMarkedTensorRankDec27ExplicitPackedArgsR2
namespace RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27
/-- A coordinate below n depends only on the part of the actual packed word below n. -/
theorem the_digit_of_an_actual_696_native_row_below_n_depends_only_on_its_prefix_dec27
 (x j n:Nat)(hj:j<n):digit10 (x%1024^n) j=digit10 x j:=by
 have dv:1024^j*1024 ∣ 1024^n:=by
  rw [←pow_succ];exact Nat.pow_dvd_pow _ (by omega)
 unfold digit10
 calc
  _=((x%1024^n)%(1024^j*1024))/1024^j:=(Nat.mod_mul_right_div_self _ _ _).symm
  _=(x%(1024^j*1024))/1024^j:=by rw [Nat.mod_mod_of_dvd x dv]
  _=_:=Nat.mod_mul_right_div_self _ _ _

theorem the_original_numeral_for_one_true_696_pivot_has_exactly_its_one_physical_digit_dec27
 (i j:Nat):digit10 (1024^i) j=if i=j then 1 else 0:=by
 unfold digit10
 by_cases h:i=j
 · subst j
   rw [if_pos rfl,Nat.div_self (by positivity)]
   rfl
 rw [if_neg h]
 by_cases hij:i<j
 · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<1024) hij)];rfl
 have hi:i=j+((i-j-1)+1):=by omega
 have same:(1024:Nat)^i=1024^j*1024^((i-j-1)+1):=by
  calc
   _=1024^(j+((i-j-1)+1)):=congrArg (fun k:Nat=>(1024:Nat)^k) hi
   _=_:=pow_add _ _ _
 rw [same,Nat.mul_div_cancel_left _ (by positivity),pow_succ]
 simp

/-- Uniform over all original owners. The former n² concrete assertions are
replaced by n integer residue receipts and this single symbolic proof.
It does not assert any product or any statement about an unverified native rank. -/
theorem each_true_696_native_physical_pivot_square_is_identity_from_one_checked_integer_prefix_per_unchanged_source_row_dec27
 {n:Nat}(data:Array Nat)(h:∀i:Fin n,data[i.val]!%1024^n=1024^i.val):
 ∀i j:Fin n,res10 data[i.val]! j.val=if i=j then 1 else 0:=by
 intro i j
 unfold res10
 rw [←the_digit_of_an_actual_696_native_row_below_n_depends_only_on_its_prefix_dec27 _ j.val n j.isLt,h i,
   the_original_numeral_for_one_true_696_pivot_has_exactly_its_one_physical_digit_dec27]
 by_cases e:i=j
 · subst j;rw [if_pos rfl,if_pos rfl];rfl
 · rw [if_neg (fun v=>e (Fin.ext v)),if_neg e];rfl
end RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27
