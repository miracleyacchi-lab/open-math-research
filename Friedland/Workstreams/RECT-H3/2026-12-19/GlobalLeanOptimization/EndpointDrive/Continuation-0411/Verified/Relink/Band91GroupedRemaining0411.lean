import Band91GroupedSlot0411
import Band91GroupedCount0411
namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

theorem grouped_band91_impossible_of_le11_0411 {n : ℕ} {M : Fin 13→ℕ}
    {d : Fin 13→Fin n} {A : Fin 13→Fin 13→ℕ}
    (h : GroupedBudget0411 13 91 134 M d A) (hm : ∀ i,M i≤11) : False := by
  have hcopy:=h
  obtain ⟨hr,hrow,hsizes,hlegal,hM,hct,hfull,hclass,hsize,hK,hX⟩:=hcopy
  let s : Fin 13→ℕ := fun i=>11-M i
  have hs : (∑ i,s i)=9 := band91_sum_defect11_0411 hm hr
  have hms (i : Fin 13) : s i+M i=11 := by
    have hh:=hm i
    change (11-M i)+M i=11
    omega
  have hd (i : Fin 13) : (d i).val+s i+s (finRotate 13 i)=9 := by
    have h1:=hms i
    have h2:=hms (finRotate 13 i)
    have h3:=hclass i
    omega
  have hpos (i : Fin 13) : 0<M i := by
    have hx : s i ≤ ∑ k,s k := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    have h1:=hms i
    omega
  obtain ⟨i,hi⟩:=band91_adjacent_le_one0411 s hs
  obtain ⟨g,hg⟩:=grouped_band91_receive0411 h (hpos i)
  have h7 : 7≤s g := by have h1:=hms g;have h2:=hd i;omega
  obtain ⟨i0,hi0,hi1⟩:=band91_adjacent_zero_of_heavy0411 s hs h7
  obtain ⟨g0,hg0⟩:=grouped_band91_receive0411 h (hpos i0)
  have h8 : 8≤s g0 := by have h1:=hms g0;have h2:=hd i0;omega
  have hunique (g : Fin 13) (hg : 8≤s g) : g=g0 := by
    by_contra hne
    have hpoint (i : Fin 13) : (if i=g then s g else 0)+(if i=g0 then s g0 else 0)≤s i := by
      by_cases hi : i=g
      · subst i
        simp [hne]
      · by_cases hj : i=g0
        · subst i
          simp [hi]
        · simp [hi,hj]
    have h2 := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hpoint i)
    have h3 : s g+s g0≤9 := by simpa [Finset.sum_add_distrib,hs] using h2
    omega
  let j := d i0
  have hj : j.val=9 := by have hh:=hd i0;change (d i0).val=9;omega
  have hAgood (i : Fin 13) (h0 : s i=0) (h1 : s (finRotate 13 i)=0) : A i g0=11 := by
    have hdi := hd i
    have hmi := hms i
    have hz (g : Fin 13) (hne : g≠g0) : A i g=0 := by
      by_contra hnot
      have hwd := grouped_band91_edge_width0411 h (Nat.pos_of_ne_zero hnot)
      have hmg := hms g
      exact hne (hunique g (by omega))
    have he : (∑ g : Fin 13,A i g)=A i g0 := by
      apply Finset.sum_eq_single g0
      · intro g _ hne
        exact hz g hne
      · intro hn
        exact (hn (Finset.mem_univ g0)).elim
    rw [hrow] at he
    omega
  have hQpt (i : Fin 13) : 11≤ (if d i=j then A i g0 else 0)+11*band91BadPair0411 s i := by
    by_cases hi : s i=0 ∧ s (finRotate 13 i)=0
    · have he : d i=j := Fin.ext (by have hh:=hd i;omega)
      have ha := hAgood i hi.1 hi.2
      simp [he,ha,band91BadPair0411,hi]
    · have hb : band91BadPair0411 s i=1 := by
        unfold band91BadPair0411
        exact if_neg hi
      rw [hb]
      omega
  have hsum := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hQpt i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have hQsum : 143 ≤ groupedQuota0411 d A j g0 + 11*(∑ i,band91BadPair0411 s i) := by
    simpa [groupedQuota0411] using hsum
  have hbad := band91_bad_pair_count0411 s hs g0
  have hQ : 99≤groupedQuota0411 d A j g0 := by omega
  let t := 91-(M g0+M ((finRotate 13).symm g0))
  have ht : 0<t := Nat.sub_pos_of_lt (hct g0)
  have htmax : t≤91 := Nat.sub_le _ _
  have hceil : 2≤(groupedQuota0411 d A j g0+t-1)/t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    omega
  have hslot := grouped_band91_slot_bound0411 h g0 j
  change (j.val+1)*((groupedQuota0411 d A j g0+t-1)/t)≤13-M g0 at hslot
  rw [hj] at hslot
  omega

#print axioms grouped_band91_impossible_of_le11_0411
end RectangularH3.Backwards107
