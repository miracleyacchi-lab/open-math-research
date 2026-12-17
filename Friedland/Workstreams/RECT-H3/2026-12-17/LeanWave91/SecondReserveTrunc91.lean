import SecondReserve90

/-! Literal fresh-root products for the omitted diagonal equations. -/
namespace RectangularH3.SecondReserve90
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def extraLeft91 (I : Finset K) (u r : K) : K[X] :=
  if u∈I then nodesPoly (insert r (I.erase u)) else nodesPoly I

noncomputable def extraRight91 (I J : Finset K) (u r : K) : K[X] :=
  if u∈I then nodesPoly J else nodesPoly (insert r (J.erase u))

theorem extra_detect91 (I J : Finset K) (hIJ : Disjoint I J)
    (r u t : K) (hr : r ∉ I ∪ J) (hu : u ∈ I ∪ J) (ht : t ∈ I ∪ J) :
    (extraLeft91 I u r).eval t * (extraRight91 I J u r).eval t ≠ 0 ↔ t = u := by
  have htr : t ≠ r := fun e => hr (e ▸ ht)
  rw [mul_ne_zero_iff]
  have ne_eval (s : Finset K) : (nodesPoly s).eval t ≠ 0 ↔ t∉s := not_congr (nodes_eval_zero s t)
  by_cases hui : u∈I
  · rw [extraLeft91,extraRight91,if_pos hui,if_pos hui,ne_eval,ne_eval]
    have huj : u∉J := Finset.disjoint_left.mp hIJ hui
    rw [Finset.mem_union] at ht
    rcases ht with hti|htj
    · have hnj : t∉J := Finset.disjoint_left.mp hIJ hti
      simp [Finset.mem_insert,Finset.mem_erase,htr,hti,hnj]
    · have hne : t ≠ u := fun e => huj (e ▸ htj)
      simp [htj,hne]
  · have huj : u∈J := (Finset.mem_union.mp hu).resolve_left hui
    rw [extraLeft91,extraRight91,if_neg hui,if_neg hui,ne_eval,ne_eval]
    rw [Finset.mem_union] at ht
    rcases ht with hti|htj
    · have hne : t ≠ u := fun e => hui (e ▸ hti)
      simp [hti,hne]
    · have hni : t∉I := fun hti => (Finset.disjoint_left.mp hIJ hti) htj
      simp [Finset.mem_insert,Finset.mem_erase,htr,htj,hni]

/-- The retained equations are satisfied with precisely the original deleted node missing. -/
theorem extra_solves_retained91 (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r u t : K) (hr : r ∉ I ∪ J)
    (hu : u∈I ∪ J) (hn : u∉R) (ht : t∈R) :
    (extraLeft91 I u r).eval t * (extraRight91 I J u r).eval t = 0 := by
  by_contra h
  have e := (extra_detect91 I J hIJ r u t hr hu (hR ht)).mp h
  exact hn (e ▸ ht)

#print axioms extra_detect91
#print axioms extra_solves_retained91
end RectangularH3.SecondReserve90
