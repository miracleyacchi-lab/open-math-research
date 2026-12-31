import FAV24R207IncidencePlan2039
open scoped BigOperators
namespace RectangularH3.FA2039S.R207Incidence2039
def K (g : Fin 13) : Nat := 21 - m g
def incoming (g : Fin 13) : Finset (Fin 13) := Finset.univ.filter (fun i => g ∈ full i)
def sp (g : Fin 13) : Finset (Fin 13) := Finset.univ.filter (fun i => 0 < d i ∧ special i=g)
def ordinary (g : Fin 13) : Finset (Fin 13) := Finset.univ.filter (fun i => i≠g ∧ g∉full i ∧ i∉sp g)
def T (g : Fin 13) : Nat := m g + ∑ i ∈ incoming g, m i
def ell (g : Fin 13) : Nat := 100 - T g
def specialM (g : Fin 13) : Nat := ∑ i ∈ sp g, m i
def d0 (g : Fin 13) : Nat := ∑ i ∈ sp g, d i
def need (g : Fin 13) : Nat := K g * ell g - (d0 g + 1)*specialM g
def avail (g : Fin 13) : Nat := ∑ i ∈ ordinary g, m i
theorem receiverGate : ∀ g : Fin 13,
    (sp g).card ≤ 1 ∧ T g ≤ 100 ∧ specialM g ≤ ell g ∧
    (∀ i ∈ ordinary g, K g ≤ m i) ∧
    (∀ i ∈ sp g, d i+1 ≤ K g ∧ K g-d i-1 ≤ f i ∧ K g-d i ≤ K i) ∧
    need g ≤ avail g ∧
    ((ordinary g).card ≤ ell g-specialM g ∨
      (0 < specialM g ∧ ell g-specialM g+1=(ordinary g).card ∧ need g+d0 g+1≤avail g)) := by
  decide +kernel
theorem incomingBudget : ∀ i : Fin 13,
    (∑ g ∈ full i, (K g - 1))+d i=m i-1 := by decide +kernel
theorem sourceDims : ∀ i : Fin 13, 0 < m i ∧ m i ≤ 21 ∧ m i + K i=21 := by decide +kernel
#print axioms receiverGate
#print axioms incomingBudget
#print axioms sourceDims
end RectangularH3.FA2039S.R207Incidence2039
