import U4OriginalNearSquareParityCycleDec27
import U1RectFromNamedRoutes
import U1AllGenuineRankMasses
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.U1AllOwner
namespace RectangularH3.V24Central
open scoped BigOperators
/-- Extension of U1EveryNativeTwoReceiverFlow.lean. Only the initial
p ranks are needed on the second edge. The first edge keeps the complement
in the full original size, including all ranks above p. -/
theorem grid_of_two_prefixes {a b c r:ℕ} {Q:Type*} [Fintype Q] [DecidableEq Q]
   (card:Fintype.card Q=c) (k:Q→ℕ) (marks:∑q,k q=r) (ab:a≤b) (small:∀q,k q<a)
   (β α:Equiv.Perm Q) (x:Q→ℕ)
   (different:∀q,β q≠q ∧ β (α.symm q)≠q ∧ β q≠β (α.symm q))
   (p:ℕ) (within:∀q,p≤k q) (cash:∀q,2*x q≤p*(p-1))
   (size:∀q,k (β q)+p≤a-k q)
   (budget:∀q,(a-k q)*(b-k q)≤r-k q +
      (k (β q)*(k (β q)-1)-2*x q)+2*x (α.symm q)):
    GridSpan a b c r:=by
  classical
  let S(q:Q):Finset ℕ:=(any_even_payment_on_the_native_grade (cash q)).choose
  have Z(q:Q):S q⊆Finset.range p ∧ (∑j∈S q,2*j)=2*x q ∧
      (∑j∈(Finset.range (k (β q))\S q),2*j)=k (β q)*(k (β q)-1)-2*x q:=by
    have u : S q⊆Finset.range p ∧ (∑j∈S q,2*j)=2*x q :=
      ⟨(any_even_payment_on_the_native_grade (cash q)).choose_spec.1,
       (any_even_payment_on_the_native_grade (cash q)).choose_spec.2.1⟩
    have sub : S q⊆Finset.range (k (β q)) := u.1.trans (Finset.range_mono (within _))
    refine ⟨u.1,u.2,?_⟩
    have eq := Finset.sum_sdiff (f:=fun j:ℕ => 2*j) sub
    rw [u.2,←Finset.mul_sum (Finset.range (k (β q))) (fun i:ℕ => i) 2,Nat.mul_comm 2 (∑ j∈Finset.range (k (β q)),j),
      Finset.sum_range_id_mul_two] at eq
    omega
  let rt(d:Q)(j:ℕ):Q:=if j∈S (β.symm d) then α (β.symm d) else β.symm d
  let pr(q d:Q):ℕ:=(if d=β q then k d else 0)+(if d=β (α.symm q) then p else 0)
  have tot(q:Q):(∑d,pr q d)=k (β q)+p:=by
    simp [pr,Finset.sum_add_distrib,Finset.sum_ite_eq']
  apply original_rectangle_from_named_router card k marks small (fun q=>(small q).trans_le ab) rt pr
  · intro q d;have ne:β q≠β (α.symm q):=(different q).2.2
    by_cases e:d=β q
    · subst d
      change (if β q=β q then k (β q) else 0)+(if β q=β (α.symm q) then p else 0)≤k (β q)
      rw [if_pos rfl,if_neg ne,Nat.add_zero]
    · change (if d=β q then k d else 0)+(if d=β (α.symm q) then p else 0)≤k d
      rw [if_neg e,Nat.zero_add]
      by_cases f:d=β (α.symm q)
      · rw [if_pos f];exact within d
      · rw [if_neg f]
        exact Nat.zero_le _
  · intro q;obtain ⟨a,b,_⟩:=different q;simp [pr,Ne.symm a,Ne.symm b]
  · intro q;rw [tot];exact size q
  · intro q;rw [tot];exact (size q).trans (Nat.sub_le_sub_right ab _)
  · intro q
    let z:=α.symm q
    have ne:β q≠β z:=(different q).2.2
    have pa:pr q (β q)=k (β q):=by simp [pr,ne,z] at *
    have pb:pr q (β z)=p:=by simp [pr,Ne.symm ne,z] at *
    let M(d:Q):ℕ:=∑j∈(Finset.range (pr q d)).filter (fun j=>rt d j=q),2*j
    have keep:(Finset.range (k (β q))\S q)⊆(Finset.range (pr q (β q))).filter (fun j=>rt (β q) j=q):=by
      intro j hj;obtain ⟨inside,no⟩:=Finset.mem_sdiff.mp hj
      exact Finset.mem_filter.mpr ⟨by rwa [pa],by simp [rt,no]⟩
    have send:S z⊆(Finset.range (pr q (β z))).filter (fun j=>rt (β z) j=q):=by
      intro j hj
      exact Finset.mem_filter.mpr ⟨by rw [pb];exact (Z z).1 hj,by simp [rt,hj,z]⟩
    have v:(∑j∈(Finset.range (k (β q))\S q),2*j)≤M (β q):=
      Finset.sum_le_sum_of_subset_of_nonneg keep (fun _ _ _=>Nat.zero_le _)
    have w:(∑j∈S z,2*j)≤M (β z):=
      Finset.sum_le_sum_of_subset_of_nonneg send (fun _ _ _=>Nat.zero_le _)
    rw [(Z q).2.2] at v;rw [(Z z).2.1] at w
    have sum:=two_distinct_contributors M (β q) (β z) ne
    have g:=budget q
    change (a-k q)*(b-k q)≤r-k q+∑d,M d
    change (a-k q)*(b-k q)≤r-k q+(k (β q)*(k (β q)-1)-2*x q)+2*x z at g
    omega
#print axioms grid_of_two_prefixes
end RectangularH3.V24Central
