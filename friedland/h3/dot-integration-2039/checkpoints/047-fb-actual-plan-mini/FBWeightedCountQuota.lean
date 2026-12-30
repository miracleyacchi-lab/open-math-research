import FBWeightedDisjointQuota
namespace RectangularH3.DotFBWeighted
open scoped BigOperators
open Finset

/-- Any two nonnegative row quotas whose sum fits the physical color set can be
realized by two genuinely disjoint finite subsets. -/
theorem disjoint_row (m u v : ℕ) (h : u+v≤m) :
    ∃ (U V:Finset (Fin m)), U.card=u ∧ V.card=v ∧ Disjoint U V := by
  classical
  let eu : Fin u ↪ Fin m := ⟨fun x => ⟨x.val, by have := x.isLt;omega⟩,
    fun x y e => Fin.ext (congrArg (fun z : Fin m => z.val) e)⟩
  let ev : Fin v ↪ Fin m := ⟨fun x => ⟨u+x.val, by have := x.isLt;omega⟩,
    fun x y e => Fin.ext (by have z := congrArg (fun z : Fin m => z.val) e;change u+x.val=u+y.val at z;omega)⟩
  let U := (Finset.univ : Finset (Fin u)).map eu
  let V := (Finset.univ : Finset (Fin v)).map ev
  refine ⟨U,V,by simp [U],by simp [V],?_⟩
  apply Finset.disjoint_left.mpr
  intro t ht hv
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp ht
  obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hv
  have e := congrArg (fun z : Fin m => z.val) (hx.trans hy.symm)
  change x.val=u+y.val at e
  have := x.isLt
  omega

/-- Actual physical U,V sets from pure integral row quotas. The explicit bound
on total weighted supply proves the original local column quotas for every
column at once, with no enumeration or search oracle. -/
theorem count_quota {I : Type*} [Fintype I] (m d j : ℕ) (u v : I→ℕ)
    (hm:1≤m) (hd:1≤d) (fits:∀i,u i+v i≤m)
    (budget:m*(d*j)+(m-1)*(d-1)≤∑ i,(u i+d*v i)) :
    ∃ U V : I→Finset (Fin m),
      (∀i,(U i).card=u i) ∧ (∀i,(V i).card=v i) ∧ (∀i,Disjoint (U i) (V i)) ∧
      (∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) := by
  classical
  choose U V hU hV hdj using fun i => disjoint_row m (u i) (v i) (fits i)
  have budget' : Fintype.card (Fin m)*(d*j)+(Fintype.card (Fin m)-1)*(d-1) ≤
      ∑ i, ((U i).card+d*(V i).card) := by simp only [Fintype.card_fin,hU,hV];exact budget
  obtain ⟨U',V',hU',hV',dis,cols⟩ := disjoint_quota U V d j hd (by simpa using hm) hdj budget'
  exact ⟨U',V',fun i=>(hU' i).trans (hU i),fun i=>(hV' i).trans (hV i),dis,cols⟩

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.disjoint_row
#print axioms RectangularH3.DotFBWeighted.count_quota
