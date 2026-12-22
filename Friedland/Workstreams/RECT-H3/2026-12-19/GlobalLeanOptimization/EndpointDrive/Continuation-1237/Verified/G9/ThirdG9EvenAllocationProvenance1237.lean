import ThirdG9StepBEvenAllocation0922

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- Concrete even-demand Step B schedule from the literal stock left by
Step A. No abstract per-receiver quotas or assignments are assumed:
the function on original labels is produced here. All destinations
are singletons, so full-owner arms and radials have their original
singleton bins; there are no shared-bridge marks in this branch. -/
theorem g9_even_allocation_with_donor_provenance1237 {u v c R : ℕ}
    (hc : c=u+1+v) (own : Fin R → Fin c) (wt : Fin R → ℕ)
    (cap H Hs : ℕ) (hH : cap≤H)
    (special carry : Finset (Fin R)) (bs : List (Finset (Fin R)))
    (hPair : bs.Pairwise Disjoint)
    (hFull : ∀ b∈bs, G9CompleteStarSums0857 wt b)
    (hCap : ∀ b∈bs, ∑ j ∈ b, wt j ≤ cap)
    (hCarry : (∑ j ∈ carry, wt j)≤cap) (hd : Disjoint carry (g9DonorUnion0922 bs))
    (hTotal : u*H≤∑ j ∈ carry ∪ g9DonorUnion0922 bs, wt j)
    (hSpecial : (∑ j ∈ special, wt j)=Hs)
    (hDis : Disjoint special (carry ∪ g9DonorUnion0922 bs))
    (hDonors : ∀ i∈carry ∪ g9DonorUnion0922 bs, u≤(own i).val)
    (hSpecialDonors : ∀ i∈special, u<(own i).val) :
    ∃ assigned : Fin u → Finset (Fin R),
    ∃ star : Fin R → Option (Fin c), ∃ target : Fin R → Finset (Fin c),
      (∀ i j, j∈target i → star i=some j ∧ own i≠j) ∧
      (∀ p, (∑ j ∈ assigned p, wt j)=H) ∧
      (∀ p i, i∈assigned p ↔ target i={g9NativeSingletonReceiver0922 hc p}) ∧
      (∀ i, i∈special ↔ target i={g9NativeSpecialReceiver0922 hc}) ∧
      (∀ p i, i ∈ assigned p → u ≤ (own i).val) ∧
      (∑ j ∈ special, wt j)=Hs := by
  classical
  let wants := List.replicate u H
  have hWant : ∀ n∈wants, cap≤n := by
    intro n hn
    exact (List.eq_of_mem_replicate hn).symm ▸ hH
  have hSum : wants.sum≤∑ j ∈ carry∪g9DonorUnion0922 bs, wt j := by
    simpa [wants,List.sum_replicate,Nat.nsmul_eq_mul] using hTotal
  obtain ⟨bins,hDP,hMass,hInside⟩ :=
    g9_ordered_bins_of_complete_donors0922 wt cap wants hWant carry bs
      hPair hFull hCap hCarry hd hSum
  have hLen : bins.length=u := by
    simpa [wants] using congrArg List.length hMass
  let ix (p : Fin u) : Fin bins.length := Fin.cast hLen.symm p
  let assigned (p : Fin u) := bins.get (ix p)
  have hBinSub (p : Fin u) : assigned p ⊆ carry∪g9DonorUnion0922 bs := by
    intro j hj
    exact hInside (g9_donor_mem_union0922 j _ bins hj (List.get_mem _ _))
  have hDist (p q : Fin u) (h : p≠q) : Disjoint (assigned p) (assigned q) := by
    rcases lt_or_gt_of_ne h with hl|hr
    · exact List.pairwise_iff_get.mp hDP _ _ (show ix p < ix q from hl)
    · exact (List.pairwise_iff_get.mp hDP _ _ (show ix q < ix p from hr)).symm
  have hMass' (p : Fin u) : (∑ j ∈ assigned p, wt j)=H := by
    have hh := congrArg (fun l : List ℕ => l[p.val]?) hMass
    have hs : p.val<bins.length := by rw [hLen]; exact p.isLt
    simpa [wants,assigned,ix,List.getElem?_eq_getElem hs,p.isLt] using hh
  let S : Fin u ⊕ Unit → Finset (Fin R) := Sum.elim assigned (fun _ => special)
  let dst : Fin u ⊕ Unit → Fin c := Sum.elim (g9NativeSingletonReceiver0922 hc)
    (fun _ => g9NativeSpecialReceiver0922 hc)
  have hDistS : ∀ p q, p≠q → Disjoint (S p) (S q) := by
    rintro (p|p) (q|q) h
    · exact hDist p q (fun h' => h (congrArg Sum.inl h'))
    · exact (hDis.mono_right (hBinSub p)).symm
    · exact hDis.mono_right (hBinSub q)
    · cases p; cases q
      exact (h rfl).elim
  have hDst : Function.Injective dst := by
    rintro (p|p) (q|q) hpq
    · have hh : p.val=q.val := congrArg (fun x : Fin c => x.val) hpq
      exact congrArg Sum.inl (Fin.ext hh)
    · have hh : p.val=u := congrArg Fin.val hpq
      have hp := p.isLt
      omega
    · have hh : u=q.val := congrArg Fin.val hpq
      have hq := q.isLt
      omega
    · cases p; cases q; rfl
  obtain ⟨star,target,ht,hRead,hNone⟩ := g9_target_of_disjoint_stars0922
    S id dst (fun d => {dst d}) hDistS (by
      intro d j hj
      change j∈({dst d}:Finset (Fin c)) at hj
      exact Finset.mem_singleton.mp hj)
  have hReverse (d : Fin u ⊕ Unit) (i : Fin R) : i∈S d ↔ target i={dst d} := by
    refine ⟨fun h => (hRead d i h).2,?_⟩
    intro he
    by_cases h : ∃ e, i∈S e
    · obtain ⟨e,he'⟩ := h
      have hd' : dst e=dst d := Finset.singleton_injective ((hRead e i he').2.symm.trans he)
      rwa [←hDst hd']
    · have hn := (hNone i (fun e he => h ⟨e,he⟩)).2
      rw [he] at hn
      exact (Finset.singleton_ne_empty _ hn).elim
  refine ⟨assigned,star,target,?_,hMass',fun p i => hReverse (.inl p) i,
    fun i => hReverse (.inr ()) i,(fun p i hi => hDonors i (hBinSub p hi)),hSpecial⟩
  intro i j hj
  refine ⟨ht i j hj,?_⟩
  have h : ∃ e, i∈S e := by
    by_contra hn
    have hm := (hNone i (fun e he => hn ⟨e,he⟩)).2
    simp [hm] at hj
  obtain ⟨d,hd'⟩ := h
  have he := (hRead d i hd').2
  rw [he] at hj
  have hEq := Finset.mem_singleton.mp hj
  subst j
  cases d with
  | inl p =>
    have hLow := hDonors i (hBinSub p hd')
    intro hEq
    have he := congrArg Fin.val hEq
    change (own i).val=p.val at he
    have hh := p.isLt
    omega
  | inr _ =>
    have hLow := hSpecialDonors i hd'
    intro hEq
    have he := congrArg Fin.val hEq
    change (own i).val=u at he
    omega

end
end RectangularH3.ThirdG9
