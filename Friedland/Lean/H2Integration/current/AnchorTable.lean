import Mathlib.Data.Fin.Basic

/- The definitions in the following block reproduce the v4 anchor indices. -/
namespace ResearchVerification.Friedland.SquareH2
namespace CompleteCoverage
def literal : Array (ℕ × ℕ) := #[(23,26),(21,23),(23,24),(21,26),(22,25),(18,26),(23,23),(15,26),(20,21),(18,21),(18,28),(17,35),(19,23),(22,26),(20,20),(20,34),(14,22),(12,71),(17,18),(14,15),(12,45),(14,17),(15,15),(15,17),(12,46),(14,18),(14,20),(14,21),(12,12),(14,23),(12,14),(12,70),(14,26),(12,33),(10,76),(12,25),(12,26),(16,20),(10,36),(10,77),(14,14),(10,16),(10,37),(12,146),(14,16),(10,24),(10,23),(12,17),(12,34),(8,15),(10,10),(12,145),(8,34),(10,17),(8,16),(8,9),(8,10),(8,33),(9,10),(9,12),(9,18),(9,41),(9,217),(11,11),(11,15),(11,17),(11,23),(11,31),(11,60),(11,144),(13,13),(13,15),(13,17),(13,18),(13,20),(13,24),(13,30),(13,36),(13,48),(13,83),(13,153),(13,781),(9,9),(9,11),(9,15),(9,21),(9,28),(9,70),(11,12),(11,16),(11,20),(11,26),(11,36),(11,45),(11,85),(11,441),(13,14),(13,16),(13,19),(13,23),(13,27),(13,33),(13,41),(13,55),(13,66),(13,108),(13,258)]
end CompleteCoverage

namespace ClosedAxes
open CompleteCoverage
def item (i : Fin 107) := literal[i.val]?.getD (0,0)
end ClosedAxes

namespace Smaller
def pending : Array (Fin 107) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52,53,57,60,61,62,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,85,86,87,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106]
open ClosedAxes
def atPending (j : Fin 94) : ℕ × ℕ := item (pending[j.val]?.getD 0)
end Smaller

namespace Further
def idxs : Array (Fin 94) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93]
def shape (j : Fin 93) := Smaller.atPending (idxs[j.val]?.getD 0)
end Further

namespace Trim
def indices : Array (Fin 93) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,83,84,85,86,87,88,89,90,91,92]
def pair (j : Fin 90) := Further.shape (indices[j.val]?.getD 0)
end Trim

namespace Fixed89
def pick (j : Fin 89) : Fin 90 := ⟨if j.val<39 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 89) := Trim.pair (pick j)
end Fixed89

namespace Fixed88
def pick (j : Fin 88) : Fin 89 := ⟨if j.val<38 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 88) := Fixed89.pair (pick j)
end Fixed88

namespace Fixed87
def pick (j : Fin 87) : Fin 88 := ⟨if j.val<71 then j.val else j.val+1, by split <;> omega⟩
def pair (j : Fin 87) := Fixed88.pair (pick j)
end Fixed87

namespace Fixed74
def mapData : Array ℕ := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,44,45,46,48,50,51,53,54,55,56,60,61,62,63,64,65,66,67,69,70,71,72,73,74,75,76,78,79,80,81,82,83,84,85,86]
def pick (j : Fin 74) : Fin 87 := ⟨(mapData[j.val]?.getD 0)%87,Nat.mod_lt _ (by decide)⟩
def pair (j : Fin 74) := Fixed87.pair (pick j)
end Fixed74

namespace Additional
open Fixed74
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def remaining : Array (Fin 74) := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,21,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45,46,47,48,50,51,52,53,54,55,56,57,58,60,61,62,63,64,66,67,68,69,70,71,72,73]
def refIndex (i : Fin 66) := remaining[i.val]?.getD 0
def nextPair (i : Fin 66) := Fixed74.pair (refIndex i)

theorem locate : ∀ i : Fin 74, i=18 ∨ i=20 ∨ i=22 ∨ i=23 ∨ i=38 ∨ i=49 ∨ i=59 ∨ i=65 ∨ ∃ j, refIndex j=i := by decide +kernel
theorem injective : ∀ i j, refIndex i=refIndex j → i=j := by decide +kernel
theorem eq5508 : Fixed74.pair 18=(17,18) := by decide +kernel
theorem eq4335 : Fixed74.pair 20=(15,17) := by decide +kernel
theorem eq4536 : Fixed74.pair 22=(14,18) := by decide +kernel
theorem eq5600 : Fixed74.pair 23=(14,20) := by decide +kernel
theorem eq5290 : Fixed74.pair 38=(10,23) := by decide +kernel
theorem eq5200 : Fixed74.pair 49=(13,20) := by decide +kernel
theorem eq4400 : Fixed74.pair 59=(11,20) := by decide +kernel
theorem eq4693 : Fixed74.pair 65=(13,19) := by decide +kernel
theorem drop (P : ℕ → ℕ → Prop)
    (h5508 : P 17 18)
    (h4335 : P 15 17)
    (h4536 : P 14 18)
    (h5600 : P 14 20)
    (h5290 : P 10 23)
    (h5200 : P 13 20)
    (h4400 : P 11 20)
    (h4693 : P 13 19)
    : (∀ i, P (Fixed74.pair i).1 (Fixed74.pair i).2) ↔
      ∀ j, P (nextPair j).1 (nextPair j).2 := by
  refine ⟨fun h j => h (refIndex j),?_⟩
  intro h i
  rcases locate i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨j,rfl⟩
  · rw [eq5508];exact h5508
  · rw [eq4335];exact h4335
  · rw [eq4536];exact h4536
  · rw [eq5600];exact h5600
  · rw [eq5290];exact h5290
  · rw [eq5200];exact h5200
  · rw [eq4400];exact h4400
  · rw [eq4693];exact h4693
  · exact h j
#print axioms drop
end Additional
end ResearchVerification.Friedland.SquareH2
