import EarlyLeafBudget90

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open EarlyResidue47

/-- The open chain has the same total cost on both bipartite sides,
up to the two boundary charges. -/
theorem open_path_cost91 (e : Nat → ℤ) (n : Nat) :
    (∑ i ∈ Finset.range n, (e (2*i)+e (2*i+1))) + e (2*n) =
    (∑ i ∈ Finset.range n, (e (2*i+1)+e (2*i+2))) + e 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      show 2*(n+1) = 2*n+2 by omega]
    omega

set_option linter.style.haveILetI false in
/-- Select the physical pairing and its legal complementary leaves first,
then charge the chosen source seat. The path's divisibility, nonnegative
remainders, and exact paid-total equality all use this same assignment. -/
theorem physical_paid_path91 {n a : Nat} (hn : 4≤n) (ha : 8≤a) (hna : n≤a)
    (own : Fin n ↪ Fin a) (S : Fin n → ℤ) (Q : Fin a → ℤ) {P : ℤ} (hP : 0<P)
    (balance : (∑ i, S i) = ∑ j, Q j)
    (hS : ∀ i, ((leafCap n a : ℤ)+2)*(2*P-1)≤S i)
    (hQ : ∀ j, 2*(2*P-1)≤Q j) :
    ∃ (paired : Fin n ↪ Fin a)
      (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a))
      (e : Nat → ℤ),
      letI : DecidablePred (fun j : Fin a => j∈Set.range paired) := Classical.decPred _
      let leaf := fun g : {j : Fin a // j ∉ Set.range paired} => charge P (Q g.val)
      let debit := leafDebit (fun g => (leaves g).1) leaf
      let u := fun i : Fin n => e (2*i.val)+e (2*i.val+1)
      let v := fun i : Fin n => e (2*i.val+1)+e (2*i.val+2)
      (∀ i, cyclicAllowed own (fullSuccessor own) i (paired i)) ∧
      (∀ (i : Fin n) (hi : i.val+1<n),
        cyclicAllowed own (fullSuccessor own) ⟨i.val+1,hi⟩ (paired i)) ∧
      (∀ g, cyclicAllowed own (fullSuccessor own) (leaves g).1 g.val) ∧
      e 0=0 ∧ e (2*n)=0 ∧
      (∀ k, e k=0 ∨ (P≤e k ∧ e k≤2*P-1)) ∧
      (∀ i, 0≤ S i-(debit i+u i) ∧ P ∣ S i-(debit i+u i)) ∧
      (∀ i, 0≤ Q (paired i)-v i ∧ P ∣ Q (paired i)-v i) ∧
      (∀ g, 0≤Q g.val-leaf g ∧ P ∣ Q g.val-leaf g) ∧
      (∑ i : Fin n, (debit i+u i)) = (∑ i : Fin n, v i)+(∑ g, leaf g) := by
  classical
  obtain ⟨paired,hown,hnext,leaves,hL⟩ := physical_open_path hn ha hna own
  letI : DecidablePred (fun j : Fin a => j∈Set.range paired) := Classical.decPred _
  let leaf := fun g : {j : Fin a // j ∉ Set.range paired} => charge P (Q g.val)
  let debit := leafDebit (fun g => (leaves g).1) leaf
  let T := fun i => S i-debit i
  have he (V : Fin n → ℤ) : (∑ i : Fin n, V i) =
        ∑ i ∈ Finset.range n, finMargin89 V i := by
    have h := Fin.sum_univ_eq_sum_range (fun i : Nat => finMargin89 V i) n
    simpa only [finMargin_val89] using h
  have bal : (∑ i ∈ Finset.range n, finMargin89 T i) ≡
         (∑ i ∈ Finset.range n, finMargin89 (Q ∘ paired) i) [ZMOD P] := by
    rw [← he,← he]
    exact leaf_paid_balance paired (fun g => (leaves g).1) S Q P balance
  have hT (i : Fin n) : 2*(2*P-1)≤T i := by
    have hcap := leaf_debit_capacity90 leaves leaf (2*P-1) (by omega) (fun g => by
      rcases charge_range hP (Q g.val) with h|h
      · change charge P (Q g.val)≤2*P-1
        rw [h]
        omega
      · exact h.2) i
    have hi := hS i
    rw [add_mul] at hi
    dsimp only [T]
    change debit i ≤ _ at hcap
    omega
  obtain ⟨e,h0,hend,hb,hdiv⟩ :=
    residue_path (finMargin89 T) (finMargin89 (Q ∘ paired)) n hP bal
  let u := fun i : Fin n => e (2*i.val)+e (2*i.val+1)
  let v := fun i : Fin n => e (2*i.val+1)+e (2*i.val+2)
  have hU (i : Fin n) : 0≤T i-u i ∧ P ∣ T i-u i := by
    refine ⟨residue_nonnegative hP (hb _) (hb _) (hT i),?_⟩
    simpa only [vertex_even,finMargin_val89,u] using hdiv (2*i.val)
  have hV (i : Fin n) : 0≤Q (paired i)-v i ∧ P ∣ Q (paired i)-v i := by
    refine ⟨residue_nonnegative hP (hb _) (hb _) (hQ (paired i)),?_⟩
    simpa only [vertex_odd,finMargin_val89,Function.comp_apply,v] using hdiv (2*i.val+1)
  refine ⟨paired,leaves,e,hown,hnext,hL,h0,hend,hb,?_,hV,?_,?_⟩
  · intro i
    have hu : S i - (debit i+u i) = T i-u i := by dsimp only [T]; omega
    change 0 ≤ S i-(debit i+u i) ∧ P ∣ S i-(debit i+u i)
    rw [hu]
    exact hU i
  · intro g
    have h := hQ g.val
    refine ⟨?_, Int.modEq_iff_dvd.mp (charge_congr P (Q g.val))⟩
    rcases charge_range hP (Q g.val) with hc|hc
    · dsimp only [leaf]
      rw [hc]
      omega
    · change 0≤Q g.val-charge P (Q g.val)
      omega
  · change (∑ i : Fin n, (debit i+u i)) = (∑ i : Fin n, v i)+(∑ g, leaf g)
    have huv : (∑ i, u i) = ∑ i, v i := by
      dsimp only [u,v]
      rw [Fin.sum_univ_eq_sum_range (fun i => e (2*i)+e (2*i+1)) n,
        Fin.sum_univ_eq_sum_range (fun i => e (2*i+1)+e (2*i+2)) n]
      simpa only [h0,hend,add_zero] using open_path_cost91 e n
    rw [Finset.sum_add_distrib,huv,sum_leafDebit]
    exact add_comm _ _

#print axioms physical_paid_path91
end RectangularH3.EarlyTransport46
