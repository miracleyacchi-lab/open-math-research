import U4OddOriginalThreeHeadFixedReversePairedTailAndAllExactExtraSeatsDec28
namespace RectangularH3.OriginalReverseEvenScheduleDec28
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- The complementary genuinely wide head (t>a), still the same original
ceilings and all actual r rows. Under the explicit literal 2E≤(a−2)L,
the three-plane head has the exact width-two perturbative shape:
a=w+2u, t=w+3u, u positive, w≥5, and t≤b. The existing fixed odd-tail
capacity theorem is consumed; no near-square/whole-fourth claim. -/
theorem actual_wide_odd_head_reverse_ceiling_and_real_two_plane_tail_under_literal_short_edge_budget_dec28
 {a b c n r E L:ℕ}
 (ha:48≤a)(ab:a≤b)(size:L=a+b-2)(cl:L+5≤c)(odd:c=2*n+3)
 (veryHigh:4*L<E)(area:r+E=a*b)(budget:c*E≤r*L)
 (ranklo:(r-1)*(L+c)<a*b*c)
 (wide:a<A L E c-2*A L E n)(literal:2*E≤(a-2)*L):
 ∃ t:ℕ, ∃ k:Fin n→ℕ,
  t=A L E c-2*A L E n ∧ a<t ∧ t≤b ∧ 2*t+5≤3*a ∧
  (∃w u:ℕ,5≤w ∧ 0<u ∧ a=w+2*u ∧ t=w+3*u) ∧
  2*E+2≤min a (t-2)*L ∧
  3*E≤t*L+2*halfBill L E n ∧ 2*halfBill L E n<2*L ∧
  2∣(2*halfBill L E n) ∧ t+(∑i,k i)=r ∧
  ∀i:Fin n, 2*seats L E i.val≤k i ∧ k i≤a ∧
    2*halfBill L E (i.val+1)+2*E≤k i*L+2*halfBill L E i.val:=by
 classical
 have hL:0<L:=by omega
 have ep:0<E:=by omega
 let total:=A L E c
 let tail:=2*A L E n
 let S:=2*halfBill L E n
 let t:=total-tail
 have wt:a<t:=wide
 have half:2*E<a*b:=by
   by_contra! h
   have rr:r≤E:=by omega
   have p:=Nat.mul_le_mul_right L rr
   have q:L*E<c*E:=Nat.mul_lt_mul_of_pos_right (by omega) ep
   rw[Nat.mul_comm L E] at q
   omega
 have qlow:c*E≤total*L:=by
   have p:c*E≤L*A L E c:=(slope_bracket (E:=E) hL c).1
   simpa only[total,Nat.mul_comm L] using p
 have qhigh:total*L<c*E+L:=by
   have p:L*A L E c<c*E+L:=(slope_bracket (E:=E) hL c).2
   simpa only[total,Nat.mul_comm L] using p
 have qc:total≤r:=(ceilDiv_le_iff_le_mul hL).mpr (by simpa only[Nat.mul_comm L] using budget)
 have sbound:S<2*L:=by
   have h:=(actual_reverse_bill_and_increase (E:=E) hL n).1
   change 2*halfBill L E n<2*L
   omega
 have sevenS:S+2≤2*L:=by
   change 2*halfBill L E n+2≤2*L
   change 2*halfBill L E n<2*L at sbound
   omega
 have td:S+2*n*E=tail*L:=by
   have p:n*E≤L*A L E n:=(slope_bracket (E:=E) hL n).1
   have q:=Nat.sub_add_cancel p
   dsimp[S,tail,halfBill]
   nlinarith only[q]
 have blt:tail*L<total*L:=by
   have x:tail*L<2*n*E+2*L:=by omega
   have y:2*n*E+2*L<c*E:=by rw[odd];nlinarith only[veryHigh]
   exact lt_of_lt_of_le (lt_trans x y) qlow
 have bsmall:tail<total:=Nat.lt_of_mul_lt_mul_right blt
 have tSplit:t+tail=total:=Nat.sub_add_cancel bsmall.le
 have prod:=congrArg (fun z:ℕ=>z*L) tSplit
 rw[Nat.add_mul] at prod
 have id:=congrArg (fun z:ℕ=>z*E) odd
 have hHead:3*E≤t*L+S:=by nlinarith only[prod,td,qlow,id]
 have hTop:t*L<3*E+L:=by nlinarith only[prod,td,qhigh,id,Nat.zero_le S]
 have aplus:(a-2)*L+2*L=a*L:=by
   rw[←Nat.add_mul,Nat.sub_add_cancel (by omega:2≤a)]
 have shortPay:2*E+2*L≤a*L:=by omega
 have wtL:(2*t+4)*L<(3*a)*L:=by nlinarith only[hTop,shortPay]
 have wbound:2*t+5≤3*a:=by
   have p:=Nat.lt_of_mul_lt_mul_right wtL
   omega
 have bwide:2*a-4<b:=by
   by_contra! near
   have nearL:3*b≤2*L:=by omega
   have p:=Nat.mul_le_mul_left a nearL
   have q:=Nat.mul_lt_mul_of_pos_left half (by decide:0<3)
   have headRat:3*E<a*L:=by nlinarith only[p,q]
   have tlt:t*L<(a+1)*L:=by nlinarith only[hTop,headRat]
   have z:=Nat.lt_of_mul_lt_mul_right tlt
   omega
 have tb:t≤b:=by omega
 have t2:2≤t:=by omega
 have split:(t-2)*L+2*L=t*L:=by
   rw[←Nat.add_mul,Nat.sub_add_cancel t2]
 have eq18t:2*E+2≤(t-2)*L:=by omega
 have eq18a:2*E+2≤a*L:=by omega
 have eq18:2*E+2≤min a (t-2)*L:=by
   by_cases le:a≤t-2
   · simpa only[min_eq_left le] using eq18a
   · simpa only[min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge le))] using eq18t
 have geom:∃w u:ℕ,5≤w ∧ 0<u ∧ a=w+2*u ∧ t=w+3*u:=by
   refine ⟨3*a-2*t,t-a,?_⟩
   omega
 have floor:a-2≤2*(a/2):=by omega
 have pp:=Nat.mul_le_mul_right L floor
 have seatCap:E≤L*(a/2):=by nlinarith only[literal,pp]
 let lower:Fin n→ℕ:=fun i=>2*seats L E i.val
 have lcap(i:Fin n):lower i≤a:=by
   have z:=no_large_terminal_owner (E:=E) hL seatCap i.val
   change 2*seats L E i.val≤a
   omega
 have lowSum:(∑i:Fin n,lower i)=tail:=by
   change (∑i:Fin n,2*seats L E i.val)=2*A L E n
   rw[←Finset.mul_sum]
   congr 1
   rw[Fin.sum_univ_eq_sum_range]
   exact all_original_reverse_seats_sum (E:=E) hL n
 have rcap:r≤n*a:=all_actual_original_rank_rows_fit_the_odd_third_two_plane_tail_capacity_dec28 ha ab size cl odd ranklo
 obtain ⟨k,each,ksum⟩:=distribute_all_extra_real_seats lower lcap
   (r:=r-t) (by omega) ((Nat.sub_le r t).trans rcap)
 refine ⟨t,k,rfl,wt,tb,wbound,geom,eq18,hHead,sbound,⟨halfBill L E n,rfl⟩,by omega,?_⟩
 intro i
 have floori:2*seats L E i.val≤k i:=(each i).1
 have capi:k i≤a:=(each i).2
 have bill:2*halfBill L E (i.val+1)+2*E=seats L E i.val*(2*L)+2*halfBill L E i.val:=
    (actual_reverse_bill_and_increase (E:=E) hL i.val).2
 have q:=Nat.mul_le_mul_right L floori
 exact ⟨floori,capi,by nlinarith only[bill,q]⟩

#print axioms actual_wide_odd_head_reverse_ceiling_and_real_two_plane_tail_under_literal_short_edge_budget_dec28
end RectangularH3.OriginalReverseEvenScheduleDec28
