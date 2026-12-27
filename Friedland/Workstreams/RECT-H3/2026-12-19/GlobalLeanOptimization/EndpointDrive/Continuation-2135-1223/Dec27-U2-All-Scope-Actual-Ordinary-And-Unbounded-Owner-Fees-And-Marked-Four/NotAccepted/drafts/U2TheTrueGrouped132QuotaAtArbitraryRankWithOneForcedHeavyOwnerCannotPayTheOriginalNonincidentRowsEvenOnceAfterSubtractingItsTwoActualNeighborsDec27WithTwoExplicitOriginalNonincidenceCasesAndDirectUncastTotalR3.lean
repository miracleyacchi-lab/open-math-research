import U4True1037OriginalWOnCanonicalRootDec27
namespace RectangularH3.Backwards107
open scoped BigOperators
set_option maxHeartbeats 3000000
/-- Strong form of the original H-cut. Keep EACH real e_g, not merely
a multiple of c. The rows are still paid by the very same A and d. -/
theorem u2_one_high_class_threshold_counts_its_actual_rows_against_only_their_individual_physical_receiver_rooms_dec27
 {a b n H:ℕ}(M:Fin a→ℕ)(d:Fin a→Fin n)(A:Fin a→Fin a→ℕ)(e:Fin a→ℕ)
 (rows:∀i,(∑g,A i g)=M i)(ep:∀g,0<e g)(half:b<2*H)
 (pay:∀g,(∑j:Fin n,(j.val+1)*((groupedQuota0411 d A j g+e g-1)/e g))≤b-M g):
 (∑i:Fin a,if H≤(d i).val+1 then M i else 0)≤∑g:Fin a,if H≤b-M g then e g else 0:=by
 classical
 have cls(g:Fin a): (∑j:Fin n,if H≤j.val+1 then groupedQuota0411 d A j g else 0)=
   ∑i:Fin a,if H≤(d i).val+1 then A i g else 0:=by
   unfold groupedQuota0411
   have one(j:Fin n):
    (if H≤j.val+1 then (∑i:Fin a,if d i=j then A i g else 0) else 0)=
    ∑i:Fin a,if d i=j then (if H≤(d i).val+1 then A i g else 0) else 0:=by
    by_cases y:H≤j.val+1
    · rw[if_pos y];apply Finset.sum_congr rfl;intro i _;by_cases eq:d i=j <;> simp [eq,y]
    · rw[if_neg y];symm;apply Finset.sum_eq_zero;intro i _;by_cases eq:d i=j <;> simp [eq,y]
   simp_rw[one];rw[Finset.sum_comm];simp
 have all:=Finset.sum_le_sum (s:=Finset.univ) (fun g _=>the_entire_high_degree_part_of_one_original_grouped_column_consumes_at_most_one_rounded_unit_dec26
   d A g (ep g) (Nat.sub_le b _) half (pay g))
 simp_rw[cls] at all
 rw[Finset.sum_comm] at all
 have rr(i:Fin a):(∑g:Fin a,if H≤(d i).val+1 then A i g else 0)=(if H≤(d i).val+1 then M i else 0):=by
  by_cases h:H≤(d i).val+1 <;> simp[h,rows]
 simpa only[rr] using all

/-- Purely sufficient scalar exclusion for the *unrestricted* old grouped
gate. A large receiver is forced by the sum of the actual consecutive
degree slacks. All nonincident rows must subsequently enter its one
rounded unit; subtracting its two exact original neighbors forces r≤c. -/
theorem u2_one_heavy_receiver_forced_by_total_deficit_and_original_high_sender_mass_cannot_cover_the_old_grouped_roster_at_any_true_rank_strictly_above_its_width_dec27
 {a b c r E H₀ H₁:ℕ}(rank:expected a b c=r)(er:E+r=a*b)(height:c<r)
 (rot:∀i:Fin a,i≠finRotate a i)(half₀:b<2*H₀)(half₁:b<2*H₁)
 (force:2*E*b<(b+1-H₀)*r)(unique:E-H₀<H₁)(edge:H₁+(E-H₀)≤b+1):
 ¬thirdExactGroupedHit0031 a b c:=by
 classical
 intro hit
 obtain ⟨_,M,n,d,A,t,rows,_,_,mb,ct,_,degree,_,pay⟩:=hit
 let N:=finRotate a
 let h(i:Fin a):ℕ:=b-M i
 let e(i:Fin a):ℕ:=c-(M i+M (N.symm i))
 have ep(i):0<e i:=Nat.sub_pos_of_lt (ct i)
 have upper(i):e i≤c:=Nat.sub_le _ _
 have tot:(∑i,M i)=r:=t.trans rank
 have blue(i):h i+M i=b:=Nat.sub_add_cancel (mb i)
 have hsum:(∑i,h i)=E:=by
  apply Nat.add_right_cancel (m:=r)
  calc
   (∑i,h i)+r=(∑i:Fin a,(h i+M i)):=by rw[Finset.sum_add_distrib,tot]
   _=(∑_i:Fin a,b):=Finset.sum_congr rfl (fun i _=>blue i)
   _=a*b:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
   _=E+r:=er.symm
 have num(i):h i+h (N i)+(d i).val=b:=by
  have lk:=degree i
  change h (N i)+(d i).val=M i at lk
  have q:=blue i;omega
 have double:(∑i:Fin a,(h i+h (N i)))=2*E:=by
  rw [Finset.sum_add_distrib,Equiv.sum_comp N h,hsum,two_mul]
 have heavy:∃g,H₀≤h g:=by
  by_contra! none
  let D:=Finset.univ.filter (fun i:Fin a=>(d i).val+1<H₀)
  have empty:(Finset.univ.filter (fun g:Fin a=>H₀≤b-M g))=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro g m;have hg: H₀≤h g:=(Finset.mem_filter.mp m).2;exact (none g).not_ge hg
  have cheap:=every_actual_132_owner_roster_is_bounded_by_low_sender_count_and_true_heavy_receiver_count_dec26 M d A e tot rows mb ep upper half₀ pay.1
  rw [empty,Finset.card_empty,zero_mul,Nat.add_zero] at cheap
  change r≤D.card*b at cheap
  have donor: D.card*(b+1-H₀)≤2*E:=by
   calc
    _=(∑i∈D,(b+1-H₀)):=by simp
    _≤∑i∈D,(h i+h (N i)):=Finset.sum_le_sum (fun i hi=>by have w:=(Finset.mem_filter.mp hi).2;have t0:=num i;omega)
    _≤∑i:Fin a,(h i+h (N i)):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
    _=2*E:=double
  have bad:(b+1-H₀)*r≤2*E*b:=by
   calc
    _≤(b+1-H₀)*(D.card*b):=Nat.mul_le_mul_left _ cheap
    _=(D.card*(b+1-H₀))*b:=by ring
    _≤_:=Nat.mul_le_mul_right b donor
  omega
 obtain ⟨g,hg⟩:=heavy
 have separate(i:Fin a)(ig:i≠g):h i+h g≤E:=by
  have u:(∑j∈({i,g}:Finset (Fin a)),h j)≤∑j,h j:=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  simpa [ig,hsum] using u
 have out(i:Fin a)(ig:i≠g)(ng:N i≠g):H₁≤(d i).val+1:=by
  have nn:i≠N i:=rot i
  have u:(∑j∈({i,N i,g}:Finset (Fin a)),h j)≤∑j,h j:=
   Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  have trois:h i+h (N i)+h g≤E:=by simpa [ig,ng,nn,hsum,Nat.add_assoc] using u
  have de:=num i;omega
 have all:=u2_one_high_class_threshold_counts_its_actual_rows_against_only_their_individual_physical_receiver_rooms_dec27 M d A e rows ep half₁ pay.1
 have bound:(∑i:Fin a,if H₁≤(d i).val+1 then M i else 0)≤e g:=by
  apply all.trans
  calc
   _≤∑i:Fin a,if i=g then e g else 0:=Finset.sum_le_sum (fun i _=>by
      by_cases ig:i=g
      · subst i;simp only [if_true];split <;> omega
      · have hu:=separate i ig;have gap:¬H₁≤b-M i:=by change ¬H₁≤h i;omega
        simp [gap,ig])
   _=e g:=by simp
 have low:(∑i:Fin a,if (d i).val+1<H₁ then M i else 0)≤ M g+M (N.symm g):=by
  calc
   _≤∑i:Fin a,((if i=g then M g else 0)+(if i=N.symm g then M (N.symm g) else 0)):=Finset.sum_le_sum (fun i _=>by
      by_cases ig:i=g
      · subst i;simp only [if_true];split <;> omega
      · by_cases pg:i=N.symm g
        · subst i;simp only [if_neg ig,if_true,zero_add];split <;> omega
        · have ng:N i≠g:=by intro q;apply pg;exact N.injective (q.trans (N.apply_symm_apply g).symm)
          have hi:=out i ig ng
          simp [ig,pg,show ¬(d i).val+1<H₁ by omega])
   _=_:=by rw [Finset.sum_add_distrib];simp
 have mass:(∑i:Fin a,if (d i).val+1<H₁ then M i else 0)+(∑i:Fin a,if H₁≤(d i).val+1 then M i else 0)=r:=by
  rw [←Finset.sum_add_distrib,←tot]
  apply Finset.sum_congr rfl;intro i _;by_cases marks:H₁≤(d i).val+1
  · simp [marks,show ¬(d i).val+1<H₁ by omega]
  · simp [marks,show (d i).val+1<H₁ by omega]
 change _≤c-(M g+M (N.symm g)) at bound
 have cap:M g+M (N.symm g)<c:=ct g
 omega

theorem u2_the_thirteen_owner_clip_point_is_outside_the_entire_original_historical_grouped_132_roster_without_a_new_computational_search_of_its_mark_lists_dec27
 :¬thirdExactGroupedHit0031 14 319 3741:=by
 apply u2_one_heavy_receiver_forced_by_total_deficit_and_original_high_sender_mass_cannot_cover_the_old_grouped_roster_at_any_true_rank_strictly_above_its_width_dec27 (r:=4103) (E:=363) (H₀:=220) (H₁:=160) <;> decide +kernel
end RectangularH3.Backwards107
