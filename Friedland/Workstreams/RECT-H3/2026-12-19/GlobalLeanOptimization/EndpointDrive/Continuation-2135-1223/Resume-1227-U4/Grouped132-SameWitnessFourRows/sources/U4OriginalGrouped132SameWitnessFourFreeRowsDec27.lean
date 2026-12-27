import U4True1037OriginalWOnCanonicalRootDec27
namespace RectangularH3.Backwards107
open scoped BigOperators
/-- Actual old132 data, with four unspent rows at every original receiver.
The allowance is the signed global volume slack, not the upper bound of a
search. This leaves the very same quotas available to subsequent consumers. -/
theorem old_grouped_132_with_four_true_slack_margins_supplies_the_same_witness_with_four_free_rows_at_every_recipient_dec27
 {a b c r:ℕ}{s:ℤ}(hit:thirdExactGroupedHit0031 a b c)(rank:expected a b c=r)
 (room:2*b≤r)(vol:(r:ℤ)*((a:ℤ)+b+c-2)-(a:ℤ)*b*c=s)
 (noZero:s<(r:ℤ)-2*b)(noOne:s<(r:ℤ)-c)
 (noTwo:s<(r:ℤ)-b+2-2*((c:ℤ)-b+2))
 (noThree:s<(r:ℤ)-b+3-3*((c:ℤ)-b+3)):
 ∃(M:Fin a→ℕ)(n:ℕ)(d:Fin a→Fin n)(A:Fin a→Fin a→ℕ),
 (∑g,M g)=r ∧ (∀g,M g+4≤b) ∧ (∀i,(∑g,A i g)=M i) ∧
 (∀i,b-M (finRotate a i)+(d i).val=M i) ∧
 (∀g,M g+M ((finRotate a).symm g)<c) ∧
 ∀g,let e:=c-(M g+M ((finRotate a).symm g));
     (∑j:Fin n,(j.val+1)*((groupedQuota0411 d A j g+e-1)/e))≤b-M g := by
 classical
 obtain ⟨_,M,n,d,A,tot,rows,_,_,mb,ct,_,weight,_,cap,pay⟩:=hit
 let N:=finRotate a
 let I:Fin a→ℤ:=fun g=>M g
 let Z:Fin a→ℤ:=fun g=>((b:ℤ)-I g)*((c:ℤ)-I g-I (N.symm g))-((r:ℤ)-I g-I (N.symm g))
 let B:Fin a→ℤ:=fun g=>(I g+I (N g)-b)*I g
 let T:Fin a→ℤ:=fun g=>↑(∑j:Fin n,j.val*groupedQuota0411 d A j g)
 have totN:(∑g,M g)=r:=tot.trans rank
 have totI:(∑g,I g)=(r:ℤ):=by dsimp[I];exact_mod_cast totN
 have num(g:Fin a):(d g).val+b=M g+M (N g):=by
   have h:=weight g;have up:=mb (N g)
   change b-M (N g)+(d g).val=M g at h;omega
 have valI(g:Fin a):((d g).val:ℤ)=I g+I (N g)-b:=by
   have z:((d g).val:ℤ)+b=I g+I (N g):=by dsimp[I];exact_mod_cast num g
   omega
 have massN:=the_actual_total_charge_of_any_original_third_grouped_mark_assignment_is_the_source_weighted_mass_Dec25 M d A rows
 have massI:(∑g,T g)=(∑i,((d i).val:ℤ)*I i):=by dsimp[T,I];exact_mod_cast massN
 have mass:(∑g,T g)=(∑i,B i):=by
   rw[massI];exact Finset.sum_congr rfl fun g _=>by dsimp[B];rw[valI]
 have nn(g:Fin a):0≤T g:=by dsimp[T];exact_mod_cast Nat.zero_le _
 have paid(g:Fin a):Z g≤T g:=by
   have m0:=mb g;have m1:=mb (N.symm g);have e:=ct g;have o:=pay g
   change M g+M (N.symm g)<c at e
   change ((↑((b-M g)*(c-(M g+M (N.symm g)))):ℤ)-↑(expected a b c-M g-M (N.symm g)))≤T g at o
   rw[rank] at o
   have room1:M g≤r:=by omega
   have room2:M (N.symm g)≤r-M g:=by omega
   rw[Nat.cast_mul,Nat.cast_sub m0,Nat.cast_sub e.le,Nat.cast_add,Nat.cast_sub room2,Nat.cast_sub room1] at o
   dsimp[Z,I]
   simpa only[sub_sub] using o
 have total:(∑g,B g)-(∑g,Z g)=s:=
   (original_owner_total_mass_minus_signed_rado_is_exact_ceil_slack_Dec25 (a:=a) b c r I totI).trans vol
 have maxB: (∑g,max 0 (-Z g))≤s:=
   true_nonnegative_payments_require_all_negative_original_rows_to_fit_global_slack_Dec25 B Z T s mass.le total nn paid
 refine ⟨M,n,d,A,totN,?_,rows,weight,ct,cap⟩
 intro g
 have neg:-Z g≤s:= (le_max_right (0:ℤ) _).trans ((Finset.single_le_sum (fun i _=>le_max_left (0:ℤ) (-Z i)) (Finset.mem_univ g)).trans maxB)
 have up:I g≤(b:ℤ):=by dsimp[I];exact_mod_cast mb g
 have predUp:I (N.symm g)≤(b:ℤ):=by dsimp[I];exact_mod_cast mb _
 by_contra! bad
 have one:(b:ℤ)<I g+4:=by dsimp[I];exact_mod_cast bad
 have prev0:0≤I (N.symm g):=by dsimp[I];positivity
 rcases (show I g=(b:ℤ) ∨ I g=(b:ℤ)-1 ∨ I g=(b:ℤ)-2 ∨ I g=(b:ℤ)-3 by omega) with h|h|h|h
 · have z:Z g= -(r:ℤ)+b+I (N.symm g):=by dsimp only[Z];rw[h];ring
   omega
 · have z:Z g=(c:ℤ)-r:=by dsimp only[Z];rw[h];ring
   omega
 · have z:Z g=2*((c:ℤ)-b+2)-(r:ℤ)+b-2-I (N.symm g):=by dsimp only[Z];rw[h];ring
   omega
 · have z:Z g=3*((c:ℤ)-b+3)-(r:ℤ)+b-3-2*I (N.symm g):=by dsimp only[Z];rw[h];ring
   omega
#print axioms old_grouped_132_with_four_true_slack_margins_supplies_the_same_witness_with_four_free_rows_at_every_recipient_dec27
end RectangularH3.Backwards107
