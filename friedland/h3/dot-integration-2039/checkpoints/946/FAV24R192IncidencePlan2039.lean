import FAV24IncidencePlanV2_2039
namespace RectangularH3.FA2039S
namespace R192Incidence2039
def m : Fin 13 → Nat := fun i => #[14,14,14,14,14,14,15,15,15,15,16,16,16][i.val]!
def full (i : Fin 13) : Finset (Fin 13) :=
  let data : Array (List (Fin 13)) :=
    #[[2,9],[9,10,11],[1,4],[2,4],[1,2],[10,12],[1,3],[4,12],[3,5],[6,7,11],[6,7,8],[0,5],[0,8]]
  (data[i.val]!).toFinset
def next (i : Fin 13) : Fin 13 := (#[2,9,1,2,1,10,1,4,3,6,6,0,0] : Array (Fin 13))[i.val]!
def special (i : Fin 13) : Fin 13 := (#[8,0,11,10,12,3,7,0,6,0,0,9,5] : Array (Fin 13))[i.val]!
def d (i : Fin 13) : Nat := #[2,0,1,1,1,5,2,4,2,0,0,3,4][i.val]!
def f (i : Fin 13) : Nat := m i-1-d i
theorem next_mem : ∀ i, next i ∈ full i := by decide +kernel
theorem no_self : ∀ i, i ∉ full i := by decide +kernel
theorem special_away : ∀ i, 0 < d i → special i ≠ i ∧ special i ∉ full i := by decide +kernel
theorem labels_card : Fintype.card (Σ i : Fin 13, Fin (m i)) = Fintype.card (Fin 192) := by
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
noncomputable def plan : IncPlan 13 21 192 where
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
end R192Incidence2039
end RectangularH3.FA2039S
