import FBWeightedCountQuota
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- Exact capacitated bipartite color allocation, reducing to the existing
ordinary Hall theorem by actual allowed cells and row-capacity dummy tokens.
No unverified network-flow theorem, no duplicated color in one row. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Sufficient and exact Hall capacity condition for selecting actual allowed
cells with each row cap and every column's exact integer demand. -/
theorem allowed_cell_cover (A:I→Finset J) (cap:I→ℕ) (demand:J→ℕ)
    (hall:∀ S:Finset J, (∑t∈S,demand t) ≤ ∑i,min (cap i) ((A i)∩S).card) :
    ∃ U:I→Finset J, (∀i,U i⊆A i) ∧ (∀i,(U i).card≤cap i) ∧
      (∀t,(univ.filter fun i=>t∈U i).card=demand t) := by
  classical
  let Dummy (i:I):ℕ:=(A i).card-cap i
  let D:=Σ t:J, Fin (demand t)
  let R:=Σ i:I, Fin (Dummy i)
  let Tok:=Sum D R
  let neigh:Tok→Finset (I×J) := fun z=>
    match z with
    | Sum.inl t => univ.filter fun e=> e.2=t.1 ∧ e.2∈A e.1
    | Sum.inr i => univ.filter fun e=> e.1=i.1 ∧ e.2∈A e.1
  have nhall : ∀ S:Finset Tok, S.card ≤ (S.biUnion neigh).card := by
    intro s
    let C:Finset J:=univ.filter fun t=>∃ k:Fin (demand t), (Sum.inl ⟨t,k⟩:Tok)∈s
    let B:Finset I:=univ.filter fun i=>∃ k:Fin (Dummy i), (Sum.inr ⟨i,k⟩:Tok)∈s
    let de : D ↪ Tok := ⟨Sum.inl,Sum.inl_injective⟩
    let re : R ↪ Tok := ⟨Sum.inr,Sum.inr_injective⟩
    let dt:Finset Tok:=(C.sigma fun t=>(univ:Finset (Fin (demand t)))).map de
    let rt:Finset Tok:=(B.sigma fun i=>(univ:Finset (Fin (Dummy i)))).map re
    have hs:s⊆dt∪rt:=by
      intro z hz
      cases z with
      | inl z=>
        rcases z with ⟨t,k⟩
        apply mem_union.mpr
        left
        apply mem_map.mpr
        refine ⟨⟨t,k⟩,?_,rfl⟩
        apply mem_sigma.mpr
        refine ⟨?_,mem_univ _⟩
        apply mem_filter.mpr
        exact ⟨mem_univ _,⟨k,hz⟩⟩
      | inr z=>
        rcases z with ⟨i,k⟩
        apply mem_union.mpr
        right
        apply mem_map.mpr
        refine ⟨⟨i,k⟩,?_,rfl⟩
        apply mem_sigma.mpr
        refine ⟨?_,mem_univ _⟩
        apply mem_filter.mpr
        exact ⟨mem_univ _,⟨k,hz⟩⟩
    have hdt:dt.card=∑t∈C,demand t:=by
      simp only [dt,Finset.card_map]
      calc
        _=∑t∈C,(univ:Finset (Fin (demand t))).card := Finset.card_sigma C (fun t=>univ)
        _=_:=by simp
    have hrt:rt.card=∑i∈B,Dummy i:=by
      simp only [rt,Finset.card_map]
      calc
        _=∑i∈B,(univ:Finset (Fin (Dummy i))).card := Finset.card_sigma B (fun i=>univ)
        _=_:=by simp
    have htoken:s.card≤(∑t∈C,demand t)+(∑i∈B,Dummy i):=
      (card_le_card hs).trans ((Finset.card_union_le dt rt).trans_eq (by rw [hdt,hrt]))
    let cell : (Σ _i:I,J) ↪ I×J := ⟨fun z=>(z.1,z.2),by
      intro a b h
      cases a with | mk i t =>
        cases b with | mk j u =>
          cases h
          rfl⟩
    let T: I→Finset J := fun i=>if i∈B then A i else A i∩C
    let cells:Finset (I×J):=(univ.sigma T).map cell
    have hcell:cells.card=∑i,(T i).card:=by simp only [cells,Finset.card_map,Finset.card_sigma]
    have hsub:cells⊆s.biUnion neigh:=by
      intro z hz
      obtain ⟨⟨i,t⟩,ht,he⟩:=mem_map.mp hz
      change (i,t)=z at he
      subst z
      have hm:(t∈T i):=(mem_sigma.mp ht).2
      by_cases hi:i∈B
      · have hat:t∈A i:=by simpa [T,hi] using hm
        obtain ⟨k,hk⟩:=(mem_filter.mp hi).2
        exact mem_biUnion.mpr ⟨Sum.inr ⟨i,k⟩,hk,by simp [neigh,hat]⟩
      · have hm':t∈A i∧t∈C:=by simpa [T,hi] using hm
        obtain ⟨k,hk⟩:=(mem_filter.mp hm'.2).2
        exact mem_biUnion.mpr ⟨Sum.inl ⟨t,k⟩,hk,by simp [neigh,hm'.1]⟩
    have hrow (i:I) : min (cap i) ((A i)∩C).card+(if i∈B then Dummy i else 0)≤(T i).card := by
      by_cases hi:i∈B
      · simp only [T,hi,if_true,Dummy]
        have h1:=min_le_left (cap i) ((A i)∩C).card
        have h2:=min_le_right (cap i) ((A i)∩C).card
        have h3:((A i)∩C).card≤(A i).card:=card_le_card inter_subset_left
        omega
      · simp only [T,hi,if_false,Nat.add_zero]
        exact min_le_right _ _
    have hsum := Finset.sum_le_sum (fun i (_:i∈(univ:Finset I))=>hrow i)
    simp only [Finset.sum_add_distrib] at hsum
    have hB : (∑i,if i∈B then Dummy i else 0)=(∑i∈B,Dummy i) := by rw [←Finset.sum_filter];simp
    rw [hB] at hsum
    have h := (Nat.add_le_add_right (hall C) (∑i∈B,Dummy i)).trans hsum
    rw [←hcell] at h
    exact htoken.trans (h.trans (card_le_card hsub))
  obtain ⟨f,hf,hneigh⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' neigh).mp nhall
  have hdem (t:J) (k:Fin (demand t)) :
      (f (Sum.inl ⟨t,k⟩)).2=t ∧ (f (Sum.inl ⟨t,k⟩)).2∈A (f (Sum.inl ⟨t,k⟩)).1 := by
    simpa [neigh] using hneigh (Sum.inl ⟨t,k⟩)
  have hdum (i:I) (k:Fin (Dummy i)) :
      (f (Sum.inr ⟨i,k⟩)).1=i ∧ (f (Sum.inr ⟨i,k⟩)).2∈A i := by
    have h : (f (Sum.inr ⟨i,k⟩)).1=i ∧ (f (Sum.inr ⟨i,k⟩)).2∈A (f (Sum.inr ⟨i,k⟩)).1 := by
      simpa [neigh] using hneigh (Sum.inr ⟨i,k⟩)
    have hh:=h.2
    rw [h.1] at hh
    exact ⟨h.1,hh⟩
  let U:I→Finset J:=fun i=>(A i).filter fun t=>∃ k:Fin (demand t), f (Sum.inl ⟨t,k⟩)=(i,t)
  have hU (i:I):U i⊆A i:=filter_subset _ _
  refine ⟨U,hU,?_,?_⟩
  · intro i
    let de : Fin (Dummy i) ↪ J := ⟨fun k=>(f (Sum.inr ⟨i,k⟩)).2,by
      intro k l h
      have he:f (Sum.inr ⟨i,k⟩)=f (Sum.inr ⟨i,l⟩):=
        Prod.ext ((hdum i k).1.trans (hdum i l).1.symm) h
      have hh:=Sum.inr_injective (hf he)
      exact eq_of_heq (Sigma.ext_iff.mp hh).2⟩
    let E:Finset J:=univ.map de
    have hE:E⊆A i:=by
      intro t ht
      obtain ⟨k,_,hk⟩:=mem_map.mp ht
      change (f (Sum.inr ⟨i,k⟩)).2=t at hk
      exact hk ▸ (hdum i k).2
    have hdis:Disjoint (U i) E:=by
      apply Finset.disjoint_left.mpr
      intro t ht he
      obtain ⟨k,hk⟩:=(mem_filter.mp ht).2
      obtain ⟨l,_,hl⟩:=mem_map.mp he
      change (f (Sum.inr ⟨i,l⟩)).2=t at hl
      have hx:f (Sum.inr ⟨i,l⟩)=(i,t):=Prod.ext (hdum i l).1 hl
      have hcontra : (Sum.inl ⟨t,k⟩:Tok)=Sum.inr ⟨i,l⟩ := hf (hk.trans hx.symm)
      cases hcontra
    have hsub:U i∪E⊆A i:=union_subset (hU i) hE
    have hcard:=card_le_card hsub
    rw [card_union_of_disjoint hdis] at hcard
    have hEc:E.card=Dummy i:=by simp [E]
    rw [hEc] at hcard
    dsimp only [Dummy] at hcard
    omega
  · intro t
    let e:Fin (demand t) ↪ I:=⟨fun k=>(f (Sum.inl ⟨t,k⟩)).1,by
      intro k l h
      have he:f (Sum.inl ⟨t,k⟩)=f (Sum.inl ⟨t,l⟩):=
        Prod.ext h ((hdem t k).1.trans (hdem t l).1.symm)
      have hh:=Sum.inl_injective (hf he)
      exact eq_of_heq (Sigma.ext_iff.mp hh).2⟩
    let E:Finset I:=univ.map e
    have eq:(univ.filter fun i=>t∈U i)=E:=by
      ext i
      constructor
      · intro hi
        obtain ⟨k,hk⟩:=(mem_filter.mp (mem_filter.mp hi).2).2
        exact mem_map.mpr ⟨k,mem_univ _,congrArg Prod.fst hk⟩
      · intro hi
        obtain ⟨k,_,hk⟩:=mem_map.mp hi
        change (f (Sum.inl ⟨t,k⟩)).1=i at hk
        have h : f (Sum.inl ⟨t,k⟩)=(i,t):=Prod.ext hk (hdem t k).1
        have hA:t∈A i:=by simpa [h] using (hdem t k).2
        exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hA,⟨k,h⟩⟩⟩
    rw [eq]
    simp [E]

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.allowed_cell_cover
