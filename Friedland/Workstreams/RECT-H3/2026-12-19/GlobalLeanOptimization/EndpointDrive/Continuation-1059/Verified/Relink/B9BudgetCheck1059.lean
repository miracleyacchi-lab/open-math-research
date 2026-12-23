import B9LocalBudget1059
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

instance (b c r : ℕ) (M : Fin 4→ℕ) (g : Fin 4) (x y : ℕ) :
    Decidable (fourReceiverNeed1059 b c r M g x y) := by
  unfold fourReceiverNeed1059
  infer_instance

def b9LocalBudget1059 (c r : ℕ) (m : Fin 4→Fin 10) : Prop :=
  let M : Fin 4→ℕ := fun i=>(m i).val
  (∑ i,M i)=r ∧
  (∀ g, 9≤M g+M ((finRotate 4).symm g) ∧ M g+M ((finRotate 4).symm g)<c) ∧
  ∀ g : Fin 4, ∃ x y : Fin 10, fourReceiverNeed1059 9 c r M g x.val y.val

instance (c r : ℕ) (m : Fin 4→Fin 10) : Decidable (b9LocalBudget1059 c r m) := by
  unfold b9LocalBudget1059
  infer_instance

theorem b9_budget_of_actual1059 {c r n : ℕ} (M : Fin 4→ℕ)
    (d : Fin 4→Fin n) (A : Fin 4→Fin 4→ℕ)
    (h : GroupedBudget0411 9 c r M d A) :
    ∃ m : Fin 4→Fin 10, b9LocalBudget1059 c r m := by
  have h0 := h
  obtain ⟨hR,hrow,hsize,hlegal,hM,hct,hfull,hclass,hS,hK,hX⟩ := h0
  let m (i : Fin 4) : Fin 10 := ⟨M i,by have := hM i;omega⟩
  refine ⟨m,hR,fun g => ⟨hfull g,hct g⟩,?_⟩
  intro g
  obtain ⟨x,y,hxy⟩ := four_grouped_receiver_need1059 M d A h g
  have hx : x<10 := by
    have hh := hxy.1
    have hh2 := hM (g+1)
    omega
  have hy : y<10 := by
    have hh := hxy.2.1
    have hh2 := hM (g+2)
    omega
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,hxy⟩

#print axioms b9_budget_of_actual1059
end RectangularH3.Backwards107
