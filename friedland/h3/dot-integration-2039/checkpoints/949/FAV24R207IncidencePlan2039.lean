import FAV24IncidencePlanV2_2039
namespace RectangularH3.FA2039S
namespace R207Incidence2039
def m : Fin 13 → Nat := fun i => #[15,15,15,15,16,16,16,16,16,16,16,17,18][i.val]!
def full (i : Fin 13) : Finset (Fin 13) :=
  let data : Array (List (Fin 13)) :=
    #[[7,8,10,12],[2,4,12],[6,7,8],[4,5,6],[0,1,3],[0,1,2],[0,7,11],[5,8,9],[4,9,11],[1,6,11],[0,1],[2,3,10],[3,5,9,10]]
  (data[i.val]!).toFinset
def next (i : Fin 13) : Fin 13 := (#[7,2,6,4,0,0,0,5,4,1,0,2,3] : Array (Fin 13))[i.val]!
def special (i : Fin 13) : Fin 13 := (#[0,7,9,10,0,0,4,6,3,8,2,5,0] : Array (Fin 13))[i.val]!
def d (i : Fin 13) : Nat := #[0,3,2,2,0,0,3,3,4,3,5,2,0][i.val]!
def f (i : Fin 13) : Nat := m i-1-d i
theorem next_mem : ∀ i, next i ∈ full i := by decide +kernel
theorem no_self : ∀ i, i ∉ full i := by decide +kernel
theorem special_away : ∀ i, 0 < d i → special i ≠ i ∧ special i ∉ full i := by decide +kernel
theorem labels_card : Fintype.card (Σ i : Fin 13, Fin (m i)) = Fintype.card (Fin 207) := by
  simp only [Fintype.card_sigma,Fintype.card_fin]
  decide +kernel
theorem split_card (i : Fin 13) (j : Fin (m i)) :
    Fintype.card (Fin (f i) ⊕ Fin (d i)) = Fintype.card {h : Fin (m i) // h ≠ j} := by
  revert j
  fin_cases i <;> decide +kernel
theorem piv_card (i : Fin 13) :
    Fintype.card (Fin (f i) ⊕ (Σ g : {g : Fin 13 // g ∈ full i}, Unit ⊕ Fin (m g.val))) =
      Fintype.card (Σ _g : {g : Fin 13 // g ∈ full i}, Fin 21) := by
  fin_cases i <;> decide +kernel
noncomputable def plan : IncPlan 13 21 207 where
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
end R207Incidence2039
end RectangularH3.FA2039S
