import EarlyActiveGate0338
import FiveAllWidthSmallFixed0711
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators
private theorem rot (g : Fin 5) : finRotate 5 g=(![1,2,3,4,0] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel
private theorem prev (g : Fin 5) : (finRotate 5).symm g=(![4,0,1,2,3] : Fin 5→Fin 5) g := by
  revert g
  decide +kernel
private def Meven (m : ℕ) (i : Fin 5) : ℕ :=
  m+(![0,0,1,0,1] : Fin 5→ℕ) i
private def rhoeven : Fin 5 ≃ Fin 5 where
  toFun := ![2,0,4,1,3]
  invFun := ![1,3,0,4,2]
  left_inv := by decide
  right_inv := by decide
private theorem rhoeven_inv (g : Fin 5) : rhoeven.symm g=(![1,3,0,4,2] : Fin 5→Fin 5) g := rfl
private theorem rhoeven_fwd (g : Fin 5) : rhoeven g=(![2,0,4,1,3] : Fin 5→Fin 5) g := rfl
private theorem even_width (m : ℕ) (g : Fin 5) :
    activeWidth0338 (Meven m) (2*m) g=(![0,1,1,1,1] : Fin 5→ℕ) g := by
  rw [activeWidth0338,rot]
  fin_cases g <;> simp [Meven] <;> omega
private theorem even_tail (m : ℕ) (_hm : 8≤m) (g : Fin 5) :
    2*m+4-(Meven m g+Meven m ((finRotate 5).symm g))=(![3,4,3,3,3] : Fin 5→ℕ) g := by
  rw [prev]
  fin_cases g <;> simp [Meven] <;> omega

private theorem active_gate_even0711 {m : ℕ} (hm : 8≤m) :
    ActivePermutationGate0338 5 (2*m) (2*m+4) (5*m+2) := by
  refine ⟨Meven m,rhoeven,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Meven, Fin.sum_univ_succ]; omega
  · intro i
    rw [rhoeven_fwd,rot]
    revert i
    decide +kernel
  · intro i
    rw [even_width]
    fin_cases i <;> simp [Meven] <;> omega
  · intro g
    fin_cases g <;> simp [Meven] <;> omega
  · intro g
    rw [prev]
    fin_cases g <;> simp [Meven] <;> omega
  · intro g
    rw [prev]
    fin_cases g <;> simp [Meven] <;> omega
  · intro g
    rw [even_width,even_tail m hm,rhoeven_inv]
    revert g
    decide +kernel
  · intro g
    dsimp
    rw [even_width,even_tail m hm,rhoeven_inv]
    fin_cases g <;> simp [Meven] <;> omega
  · intro g
    dsimp
    rw [even_width,even_tail m hm,rhoeven_inv,prev]
    fin_cases g <;> simp [Meven] <;> omega

private def Modd (m : ℕ) (i : Fin 5) : ℕ :=
  m+(![1,0,1,1,1] : Fin 5→ℕ) i
private def rhoodd : Fin 5 ≃ Fin 5 where
  toFun := ![3,0,4,1,2]
  invFun := ![1,3,4,0,2]
  left_inv := by decide
  right_inv := by decide
private theorem rhoodd_inv (g : Fin 5) : rhoodd.symm g=(![1,3,4,0,2] : Fin 5→Fin 5) g := rfl
private theorem rhoodd_fwd (g : Fin 5) : rhoodd g=(![3,0,4,1,2] : Fin 5→Fin 5) g := rfl
private theorem odd_width (m : ℕ) (g : Fin 5) :
    activeWidth0338 (Modd m) (2*m+1) g=(![0,0,1,1,1] : Fin 5→ℕ) g := by
  rw [activeWidth0338,rot]
  fin_cases g <;> simp [Modd] <;> omega
private theorem odd_tail (m : ℕ) (_hm : 4≤m) (g : Fin 5) :
    2*m+5-(Modd m g+Modd m ((finRotate 5).symm g))=(![3,4,4,3,3] : Fin 5→ℕ) g := by
  rw [prev]
  fin_cases g <;> simp [Modd] <;> omega

private theorem active_gate_odd0711 {m : ℕ} (hm : 4≤m) :
    ActivePermutationGate0338 5 (2*m+1) (2*m+5) (5*m+4) := by
  refine ⟨Modd m,rhoodd,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [Modd, Fin.sum_univ_succ]; omega
  · intro i
    rw [rhoodd_fwd,rot]
    revert i
    decide +kernel
  · intro i
    rw [odd_width]
    fin_cases i <;> simp [Modd] <;> omega
  · intro g
    fin_cases g <;> simp [Modd] <;> omega
  · intro g
    rw [prev]
    fin_cases g <;> simp [Modd] <;> omega
  · intro g
    rw [prev]
    fin_cases g <;> simp [Modd] <;> omega
  · intro g
    rw [odd_width,odd_tail m hm,rhoodd_inv]
    revert g
    decide +kernel
  · intro g
    dsimp
    rw [odd_width,odd_tail m hm,rhoodd_inv]
    fin_cases g <;> simp [Modd] <;> omega
  · intro g
    dsimp
    rw [odd_width,odd_tail m hm,rhoodd_inv,prev]
    fin_cases g <;> simp [Modd] <;> omega

private theorem active_gate_odd_20711 : ActivePermutationGate0338 5 5 9 14 := by
  refine ⟨(![3,2,3,3,3] : Fin 5→ℕ),⟨![2,0,4,1,3],![1,3,0,4,2],by decide,by decide⟩,?_⟩
  decide +kernel
private theorem active_gate_odd_30711 : ActivePermutationGate0338 5 7 11 19 := by
  refine ⟨(![3,4,4,3,5] : Fin 5→ℕ),⟨![2,0,4,1,3],![1,3,0,4,2],by decide,by decide⟩,?_⟩
  decide +kernel

/-- Every large even gap-four format is already in the historical active cut. -/
theorem five_gap_four_even_active0711 {m : ℕ} (hm : 8≤m) :
    activePermutationHit0338 5 (2*m) (2*m+4) := by
  unfold activePermutationHit0338
  rw [expected_five_gap_four_even_wide0711 hm]
  exact active_gate_even0711 hm

/-- Every odd gap-four format is already in the historical active cut. -/
theorem five_gap_four_odd_active0711 {m : ℕ} (hm : 2≤m) :
    activePermutationHit0338 5 (2*m+1) (2*m+5) := by
  unfold activePermutationHit0338
  rw [expected_five_gap_four_odd0711 hm]
  by_cases h4 : 4≤m
  · exact active_gate_odd0711 h4
  have h : m=2 ∨ m=3 := by omega
  rcases h with rfl|rfl
  · exact active_gate_odd_20711
  · exact active_gate_odd_30711

#print axioms five_gap_four_even_active0711
#print axioms five_gap_four_odd_active0711
end RectangularH3.Backwards107
