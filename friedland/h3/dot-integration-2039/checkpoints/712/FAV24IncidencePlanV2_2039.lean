import FAV24Divided2039
import Mathlib.Data.Fintype.CardEmbedding
namespace RectangularH3.FA2039S
structure IncPlan (a b r : ℕ) where
  M : Fin a→ℕ
  labels : (Σ i : Fin a, Fin (M i)) ≃ Fin r
  full : Fin a→Finset (Fin a)
  next : Fin a→Fin a
  nextMem : ∀ i, next i ∈ full i
  noSelf : ∀ i, i ∉ full i
  special : Fin a→Fin a
  d : Fin a→ℕ
  f : Fin a→ℕ
  spAway : ∀ i, 0 < d i → special i ≠ i ∧ special i ∉ full i
  split : ∀ (i : Fin a) (j : Fin (M i)), (Fin (f i) ⊕ Fin (d i)) ≃ {h : Fin (M i) // h ≠ j}
  piv : ∀ i, (Fin (f i) ⊕ (Σ g : {g : Fin a // g ∈ full i}, Unit ⊕ Fin (M g.val))) ≃
    (Σ _g : {g : Fin a // g ∈ full i}, Fin b)
#print axioms IncPlan
namespace R219Incidence2039
def m : Fin 13 → Nat := fun i => #[18,17,17,17,17,17,17,17,17,17,16,16,16][i.val]!
def full (i : Fin 13) : Finset (Fin 13) :=
  let data : Array (List (Fin 13)) :=
    #[[10,11,9],[10,2,3],[11,4,5],[12,6,7],[12,8,9],[10,11,0],[10,11,12],[0,5,6,8],[1,2,3,4],[12,7,1,0],[1,2,3],[4,5,6],[7,8,9]]
  (data[i.val]!).toFinset
def next (i : Fin 13) : Fin 13 := (#[10,10,11,12,12,10,10,0,1,12,1,4,7] : Array (Fin 13))[i.val]!
def special (i : Fin 13) : Fin 13 := (#[1,5,6,8,3,9,0,12,0,0,4,7,2] : Array (Fin 13))[i.val]!
def d (i : Fin 13) : Nat := #[3,3,3,3,3,3,1,1,0,0,3,3,3][i.val]!
def f (i : Fin 13) : Nat := m i-1-d i
theorem next_mem : ∀ i, next i ∈ full i := by decide +kernel
theorem no_self : ∀ i, i ∉ full i := by decide +kernel
theorem special_away : ∀ i, 0 < d i → special i ≠ i ∧ special i ∉ full i := by decide +kernel
theorem labels_card : Fintype.card (Σ i : Fin 13, Fin (m i)) = Fintype.card (Fin 219) := by
  simp only [Fintype.card_sigma,Fintype.card_fin]
  decide +kernel
theorem split_card (i : Fin 13) (j : Fin (m i)) :
    Fintype.card (Fin (f i) ⊕ Fin (d i)) = Fintype.card {h : Fin (m i) // h ≠ j} := by
  revert j
  fin_cases i <;> decide +kernel
theorem piv_card (i : Fin 13) :
    Fintype.card (Fin (f i) ⊕ (Σ g : {g : Fin 13 // g ∈ full i}, Unit ⊕ Fin (m g.val))) =
      Fintype.card (Σ _g : {g : Fin 13 // g ∈ full i}, Fin 22) := by
  fin_cases i <;> decide +kernel
noncomputable def plan : IncPlan 13 22 219 where
  M := m
  labels := Fintype.equivOfCardEq labels_card
  full := full
  next := next
  nextMem := next_mem
  noSelf := no_self
  special := special
  d := d
  f := f
  spAway := special_away
  split := fun i j=>Fintype.equivOfCardEq (split_card i j)
  piv := fun i=>Fintype.equivOfCardEq (piv_card i)
#print axioms next_mem
#print axioms no_self
#print axioms special_away
#print axioms labels_card
#print axioms split_card
#print axioms piv_card
#print axioms plan
end R219Incidence2039
end RectangularH3.FA2039S
