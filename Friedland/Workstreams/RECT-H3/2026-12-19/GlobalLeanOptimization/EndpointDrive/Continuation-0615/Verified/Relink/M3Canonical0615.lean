import M3Rotate0615
import M3ClassMax240615
namespace RectangularH3.Backwards107.M3Check0534
set_option maxRecDepth 10000
theorem classified_max3_0615 : classified0615 3=true := by decide +kernel
#print axioms classified_max3_0615
end RectangularH3.Backwards107.M3Check0534

namespace RectangularH3.Backwards107.M3Check0534
open scoped BigOperators Nat

def word0615 (w : Fin 7→ℕ) : List ℕ := [w 0,w 1,w 2,w 3,w 4,w 5,w 6]

theorem word_get0615 (w : Fin 7→ℕ) (i : Fin 7) :
    ((word0615 w)[i.val]?).getD 0=w i := by
  fin_cases i <;> rfl

theorem word_rotate0615 (w : Fin 7→ℕ) (k : Fin 7) :
    word0615 (fun i=>w (i+k))=(word0615 w).drop k.val++(word0615 w).take k.val := by
  fin_cases k <;> rfl

theorem classify_word0615 (w : Fin 7→ℕ) (hD : ∀ i,w i≤4)
    (hSum : (∑ i,w i)=9) (hValid : ownerValid w)
    (hmax : ∀ i,w i≤w 0) : word0615 w ∈ candidates0615 := by
  let xs := [w 1,w 2,w 3,w 4,w 5,w 6]
  have hx : ∀ x∈xs,x≤w 0 := by
    intro x hx
    simp [xs] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hmax 1
    · exact hmax 2
    · exact hmax 3
    · exact hmax 4
    · exact hmax 5
    · exact hmax 6

  have hS := hSum
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at hS
  change w 0+(w 1+(w 2+(w 3+(w 4+(w 5+w 6)))))=9 at hS
  have hxs : xs.sum=9-w 0 := by
    simp [xs]
    omega
  have hl : 2≤w 0 := by
    by_contra! hn
    have hsum : (∑ i,w i)≤∑ i : Fin 7,(1:ℕ) := Finset.sum_le_sum
      (fun i _=>by have:=hmax i;omega)
    simp [hSum] at hsum
  have hu := hD 0
  have hC : classified0615 (w 0)=true := by
    have hcases : w 0=2 ∨ w 0=3 ∨ w 0=4 := by omega
    rcases hcases with he|he|he
    · rw [he];exact classified_max2_0615
    · rw [he];exact classified_max3_0615
    · rw [he];exact classified_max4_0615
  have hm := words_complete0615 (w 0) xs hx
  rw [hxs] at hm
  change xs∈words0615 (w 0) 6 (9-w 0) at hm
  have hc := List.all_eq_true.mp hC xs hm
  have ho : ownerWord0615 (w 0::xs)=true := flatCheap_sound0615 w hValid
  change (!ownerWord0615 (w 0::xs) || candidates0615.contains (w 0::xs))=true at hc
  rw [ho] at hc
  apply List.contains_iff_mem.mp
  simpa [word0615,xs] using hc

def canon0615 : List (List ℕ) := [
  [2,1,1,2,1,1,1],
  [2,2,0,1,2,1,1],
  [2,2,1,0,1,2,1],
  [2,2,1,1,1,1,1],
  [2,2,1,1,2,1,0],
  [2,2,1,2,1,0,1],
  [2,2,1,2,2,0,0],
  [2,2,2,1,0,1,1],
  [2,2,2,1,1,0,1],
  [2,2,2,2,0,0,1],
  [2,2,2,2,1,0,0],
  [3,2,1,1,1,0,1]]

theorem canon_complete0615 :
    candidates0615.all (fun l=>(List.finRange 7).any
      (fun k=>canon0615.contains (l.drop k.val++l.take k.val)))=true := by decide +kernel

theorem budget_canonical0615 {n : ℕ} {M : Fin 7→ℕ} {d : Fin 7→Fin n}
    {A : Fin 7→Fin 7→ℕ} (h : GroupedBudget0411 7 17 29 M d A) :
    ∃ M' : Fin 7→ℕ, ∃ d' : Fin 7→Fin n, ∃ A' : Fin 7→Fin 7→ℕ,
      GroupedBudget0411 7 17 29 M' d' A' ∧
      word0615 (fun i=>(d' i).val)∈canon0615 := by
  obtain ⟨M',d',A',h',hMax⟩:=budget_max_front0615 h
  obtain ⟨hD,hS,_,hValid⟩:=owner_necessary h'
  let w : Fin 7→ℕ := fun i=>(d' i).val
  have hw : word0615 w∈candidates0615 := classify_word0615 w hD hS hValid hMax
  have hc := List.all_eq_true.mp canon_complete0615 (word0615 w) hw
  obtain ⟨k,_,hk⟩:=List.any_eq_true.mp hc
  refine ⟨fun i=>M' (i+k),fun i=>d' (i+k),fun i g=>A' (i+k) (g+k),budget_rotate0615 h' k,?_⟩
  change word0615 (fun i=>w (i+k))∈canon0615
  rw [word_rotate0615]
  exact List.contains_iff_mem.mp hk

#print axioms classify_word0615
#print axioms budget_canonical0615
end RectangularH3.Backwards107.M3Check0534
