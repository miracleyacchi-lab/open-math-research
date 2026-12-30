import FBWeightedCountQuota
namespace RectangularH3.DotFBWeighted
open scoped BigOperators
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A unit-bounded weighted array can be balanced from above whenever its
aggregate capacity is enough. Genuine permutations, one per row. -/
theorem exists_ceiling_one (w:I→J→ℕ) (cap:ℕ) (hJ:1≤Fintype.card J)
    (hw:∀i t,w i t≤1) (budget:(∑i, ∑t,w i t)≤Fintype.card J*cap) :
    ∃ p:I→Equiv.Perm J, ∀t,(∑i,w i (p i t))≤cap := by
  classical
  obtain ⟨p,hp⟩:=exists_balanced w 1 hw
  let L:J→ℕ:=fun t=>∑i,w i (p i t)
  have total:(∑t,L t)=∑i,∑t,w i t := by
    dsimp only [L]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp (p i) (w i)
  refine ⟨p,?_⟩
  intro t
  change L t≤cap
  by_contra ht
  have hlow : ∀x, cap≤L x := by
    intro x
    have h := hp t x
    change L t≤L x+1 at h
    omega
  have rest : (Fintype.card J-1)*cap≤∑x∈Finset.univ.erase t,L x := by
    calc
      _ = ∑x∈Finset.univ.erase t,cap := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x _=>hlow x)
  have split:=Finset.sum_erase_add (s:=Finset.univ) (f:=L) (Finset.mem_univ t)
  have hid : (Fintype.card J-1)*cap+cap=Fintype.card J*cap := by
    calc
      _ = (Fintype.card J-1+1)*cap := by rw [Nat.add_mul];simp
      _ = _ := by rw [Nat.sub_add_cancel hJ]
  omega

private theorem reserve_indicator {K:Type*} [Fintype K] [DecidableEq K]
    (S:Finset K) : (∑ t:K, if t∈S then (1:ℕ) else 0)=S.card := by
  classical
  rw [← Finset.sum_filter]
  simp

/-- Exact binary reserve cover. Each requested color t is sent to need(t)
DISTINCT real rows. Each row receives at most cap DISTinct colors. There is no
multiset repetition, no Hall oracle, and no uniform genericity requirement. -/
theorem binary_reserve_cover (n m cap:ℕ) (need:Fin m→ℕ)
    (hn:1≤n) (hneed:∀t,need t≤n) (budget:(∑t,need t)≤n*cap) :
    ∃ U:Fin n→Finset (Fin m), (∀i,(U i).card≤cap) ∧
      (∀t,(univ.filter fun i=>t∈U i).card=need t) := by
  classical
  choose R S hR hS hdis using fun t=>disjoint_row n (need t) 0 (by simpa using hneed t)
  let w:Fin m→Fin n→ℕ := fun t i=>if i∈R t then 1 else 0
  have total : (∑t,∑i,w t i)=∑t,need t := by
    apply Finset.sum_congr rfl
    intro t _
    simp only [w,reserve_indicator,hR]
  obtain ⟨p,hp⟩:=exists_ceiling_one w cap (by simpa using hn)
    (by intro t i; by_cases h:i∈R t <;> simp [w,h]) (by rw [total];simpa using budget)
  let U:Fin n→Finset (Fin m):=fun i=>univ.filter fun t=>p t i∈R t
  refine ⟨U,?_,?_⟩
  · intro i
    calc
      (U i).card=∑t,if t∈U i then (1:ℕ) else 0 := (reserve_indicator (U i)).symm
      _=∑t,w t (p t i) := by simp [U,w]
      _≤cap := hp i
  · intro t
    calc
      (univ.filter fun i=>t∈U i).card=∑i, if i∈(univ.filter fun i=>t∈U i) then (1:ℕ) else 0 :=
        (reserve_indicator _).symm
      _=∑i,w t (p t i) := by simp [U,w]
      _=∑i,w t i := Equiv.sum_comp (p t) (w t)
      _=need t := by simp only [w,reserve_indicator,hR]
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.exists_ceiling_one
#print axioms RectangularH3.DotFBWeighted.binary_reserve_cover
