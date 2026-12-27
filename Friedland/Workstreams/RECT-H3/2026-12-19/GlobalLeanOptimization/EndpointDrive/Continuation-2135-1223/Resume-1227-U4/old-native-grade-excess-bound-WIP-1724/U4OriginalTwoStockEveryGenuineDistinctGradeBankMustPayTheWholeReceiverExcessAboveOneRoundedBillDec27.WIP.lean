import U1AllIndividualNativeGradeFlowsAtAnyDimensionsHaveAUniformFiniteCertificateAndAnExactPhysicalGridDec25
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open scoped BigOperators Nat
namespace RectangularH3.Backwards107.YearEnd
set_option maxHeartbeats 1800000

private theorem min_sum_le_sum_min_dec27 {I:Type*} [DecidableEq I]
 (s:Finset I) (f:I→ℕ) (Q:ℕ):
 min Q (∑ i∈s,f i)≤∑ i∈s,min Q (f i):=by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s ni ih =>
   rw[Finset.sum_insert ni,Finset.sum_insert ni]
   have x : min Q (f i+∑ j∈s,f j)≤min Q (f i)+min Q (∑ j∈s,f j):=by omega
   exact x.trans (Nat.add_le_add_left ih _)

/-- General second capacity bound for the *same* distinct physical native
grade sets. No rearrangement, arbitrary light/heavy counts and budget. 
Every light's excess over its one rounded bill pays the positive part of
all the individual grades larger than that bill. -/
theorem true_whole_native_grade_bank_requires_a_high_grade_excess_budget_dec27
 {N H n Q U:ℕ}
 (I:Fin N→Fin H→Finset ℕ)
 (inside:∀ l h j,j∈I l h→j≤n)
 (dis:∀ h l v,l≠v→Disjoint (I l h) (I v h))
 (even:Q%2=0)
 (light:∀ l,Q≤∑ h,∑ j∈I l h,2*j)
 (heavy:∀ h,(∑ l,∑ j∈I l h,2*j)≤U):
 N*Q≤H*(Q/2)*(Q/2+1)+n*(H*U-N*Q):=by
 classical
 let P (l:Fin N)(h:Fin H):ℕ:=∑ j∈I l h,2*j
 let X (l:Fin N)(h:Fin H):ℕ:=∑ j∈I l h,2*j-Q
 let M (l:Fin N)(h:Fin H):ℕ:=∑ j∈I l h,min Q (2*j)
 let S (l:Fin N)(h:Fin H):ℕ:=∑ j∈I l h,if 2*j≤Q then 2*j else 0
 have split(l h):M l h+X l h=P l h:=by
   unfold M X P
   rw[←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro j _
   omega
 have Mlow(l):Q≤∑ h,M l h:=by
   have outer:=min_sum_le_sum_min_dec27 (Finset.univ:Finset (Fin H)) (P l) Q
   have inner: (∑ h,min Q (P l h))≤∑ h,M l h:=by
     apply Finset.sum_le_sum
     intro h _
     exact min_sum_le_sum_min_dec27 (I l h) (fun j=>2*j) Q
   have g:Q≤∑ h,P l h:=light l
   rw[min_eq_left g] at outer
   exact outer.trans inner
 have massEq:(∑ l,∑ h,M l h)+(∑ l,∑ h,X l h)=∑ l,∑ h,P l h:=by
   rw[←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro l _
   rw[←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl (fun h _=>split l h)
 have clipTotal:N*Q≤∑ l,∑ h,M l h:=by
   have z:=Finset.sum_le_sum (fun l (_:l∈(Finset.univ:Finset (Fin N)))=>Mlow l)
   simpa [Nat.mul_comm] using z
 have total: (∑ l,∑ h,P l h)≤H*U:=by
   rw[Finset.sum_comm]
   have z:=Finset.sum_le_sum (fun h (_:h∈(Finset.univ:Finset (Fin H)))=>heavy h)
   simpa [P] using z
 have excess:(∑ l,∑ h,X l h)≤H*U-N*Q:=by omega
 have smallEach(h):(∑ l,S l h)≤(Q/2)*(Q/2+1):=by
   let J:Finset ℕ:=(Finset.univ:Finset (Fin N)).biUnion (fun l=>I l h)
   have eq:(∑ j∈J,if 2*j≤Q then 2*j else 0)=∑ l,S l h:=by
     unfold J
     rw[Finset.sum_biUnion (fun i _ v _ ne=>dis h i v ne)]
     rfl
   rw[←eq,←Finset.sum_filter]
   have sub:J.filter (fun j=>2*j≤Q)⊆Finset.range (Q/2+1):=by
     intro j hj
     have y:2*j≤Q:=(Finset.mem_filter.mp hj).2
     exact Finset.mem_range.mpr (by omega)
   calc _ ≤ ∑ j∈Finset.range (Q/2+1),2*j :=
         Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)
        _=(Q/2)*(Q/2+1):=by
          have eq:=Finset.sum_range_id_mul_two (Q/2+1)
          rw[←Finset.mul_sum,Nat.mul_comm 2]
          simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using eq
 have smallTotal:(∑ l,∑ h,S l h)≤H*(Q/2)*(Q/2+1):=by
   rw[Finset.sum_comm]
   have z:=Finset.sum_le_sum (fun h (_:h∈(Finset.univ:Finset (Fin H)))=>smallEach h)
   simpa [Nat.mul_assoc] using z
 have individual(l h):P l h≤S l h+n*X l h:=by
   unfold P S X
   rw[Finset.mul_sum,←Finset.sum_add_distrib]
   apply Finset.sum_le_sum
   intro j hj
   by_cases hi:2*j≤Q
   · rw[if_pos hi,Nat.sub_eq_zero_of_le hi,mul_zero,Nat.add_zero]
   · rw[if_neg hi,Nat.zero_add]
     have b:2≤2*j-Q:=by omega
     have bb:=Nat.mul_le_mul_left n b
     have jj:=inside l h j hj
     omega
 have sumBound:(∑ l,∑ h,P l h)≤(∑ l,∑ h,S l h)+n*(∑ l,∑ h,X l h):=by
   rw[Finset.mul_sum,←Finset.sum_add_distrib]
   apply Finset.sum_le_sum
   intro l _
   rw[Finset.mul_sum,←Finset.sum_add_distrib]
   exact Finset.sum_le_sum (fun h _=>individual l h)
 have e:=Nat.mul_le_mul_left n excess
 omega
#check @true_whole_native_grade_bank_requires_a_high_grade_excess_budget_dec27
#print axioms true_whole_native_grade_bank_requires_a_high_grade_excess_budget_dec27
end RectangularH3.Backwards107.YearEnd
