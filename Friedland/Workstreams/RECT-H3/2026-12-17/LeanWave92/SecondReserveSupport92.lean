import SecondReserveBasis91
import SecondReserveContact92

/-! Recover the actual disjoint root supports of every basis product. -/
namespace RectangularH3.SecondReserve90
open Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

theorem trunc_supports92 (I J R : Finset K) (hIJ : Disjoint I J) (hR : R ⊆ I ∪ J)
    (r : K) (hr : r∉I ∪ J) (i : TruncIdx91 I J R) :
    ∃ S T : Finset K, Disjoint S T ∧ R ⊆ S∪T ∧ S.card=I.card ∧ T.card=J.card ∧
      truncFactors91 I J R r i = (nodesPoly S,nodesPoly T) := by
  classical
  have hrI : r∉I := fun h => hr (Finset.mem_union_left _ h)
  have hrJ : r∉J := fun h => hr (Finset.mem_union_right _ h)
  rcases i with (⟨⟩|p)|u
  · exact ⟨I,J,hIJ,hR,rfl,rfl,rfl⟩
  · let s : K := p.1
    let t : K := p.2
    have hs : s∈I := p.1.property
    have ht : t∈J := p.2.property
    have hs' : s∉J := Finset.disjoint_left.mp hIJ hs
    have ht' : t∉I := fun h => (Finset.disjoint_left.mp hIJ h) ht
    have hdiff : s ≠ t := fun e => hs' (e ▸ ht)
    refine ⟨insert t (I.erase s),insert s (J.erase t),?_,?_,?_,?_,rfl⟩
    · rw [Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_insert,Finset.mem_erase] at hx hy
      rcases hx with he|hxs <;> rcases hy with hf|hyt
      · exact hdiff (hf.symm.trans he)
      · exact hyt.1 he
      · exact hxs.1 hf
      · exact (Finset.disjoint_left.mp hIJ hxs.2) hyt.2
    · intro x hx
      have h := hR hx
      rw [Finset.mem_union] at h ⊢
      rcases h with hx|hx
      · by_cases e : x=s
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl e))
        · exact Or.inl (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨e,hx⟩)))
      · by_cases e : x=t
        · exact Or.inl (Finset.mem_insert.mpr (Or.inl e))
        · exact Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨e,hx⟩)))
    · rw [Finset.card_insert_of_notMem (fun h => ht' (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hs]
      have hh : 0<I.card := Finset.card_pos.mpr ⟨s,hs⟩
      omega
    · rw [Finset.card_insert_of_notMem (fun h => hs' (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ht]
      have hh : 0<J.card := Finset.card_pos.mpr ⟨t,ht⟩
      omega
  · let s : K := u
    have hs : s∈I∪J ∧ s∉R := Finset.mem_sdiff.mp u.property
    by_cases h : s∈I
    · refine ⟨insert r (I.erase s),J,?_,?_,?_,rfl,?_⟩
      · rw [Finset.disjoint_left]
        intro x hx hy
        rcases Finset.mem_insert.mp hx with e|he
        · exact hrJ (e ▸ hy)
        · exact (Finset.disjoint_left.mp hIJ (Finset.mem_of_mem_erase he)) hy
      · intro x hx
        rcases Finset.mem_union.mp (hR hx) with hx'|hx'
        · apply Finset.mem_union_left
          apply Finset.mem_insert_of_mem
          exact Finset.mem_erase.mpr ⟨fun e => hs.2 (e ▸ hx),hx'⟩
        · exact Finset.mem_union_right _ hx'
      · rw [Finset.card_insert_of_notMem (fun hh => hrI (Finset.mem_of_mem_erase hh)),
          Finset.card_erase_of_mem h]
        have hh : 0<I.card := Finset.card_pos.mpr ⟨s,h⟩
        omega
      · change (extraLeft91 I s r,extraRight91 I J s r) = _
        rw [extraLeft91,extraRight91,if_pos h,if_pos h]
    · have hj : s∈J := (Finset.mem_union.mp hs.1).resolve_left h
      refine ⟨I,insert r (J.erase s),?_,?_,rfl,?_,?_⟩
      · rw [Finset.disjoint_left]
        intro x hx hy
        rcases Finset.mem_insert.mp hy with e|he
        · exact hrI (e ▸ hx)
        · exact (Finset.disjoint_left.mp hIJ hx) (Finset.mem_of_mem_erase he)
      · intro x hx
        rcases Finset.mem_union.mp (hR hx) with hx'|hx'
        · exact Finset.mem_union_left _ hx'
        · apply Finset.mem_union_right
          apply Finset.mem_insert_of_mem
          exact Finset.mem_erase.mpr ⟨fun e => hs.2 (e ▸ hx),hx'⟩
      · rw [Finset.card_insert_of_notMem (fun hh => hrJ (Finset.mem_of_mem_erase hh)),
          Finset.card_erase_of_mem hj]
        have hh : 0<J.card := Finset.card_pos.mpr ⟨s,hj⟩
        omega
      · change (extraLeft91 I s r,extraRight91 I J s r) = _
        rw [extraLeft91,extraRight91,if_neg h,if_neg h]

#print axioms trunc_supports92
end RectangularH3.SecondReserve90
