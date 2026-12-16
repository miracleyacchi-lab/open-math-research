import NarrowCheck27

/-! A typed residual for a not-yet-complete strip, without asking that any
of the remaining cases have an AOP proof. -/
namespace RectangularH3.SplitBatch27.Narrow

def Pay (a : Nat) (todo : List Nat) : Prop :=
  ∀ ⦃z⦄, z ∈ needed a → Routed z ∨ z ∈ todo

theorem mem_merge {x : Nat} {n : Nat} {xs ys : List Nat}
    (hm : x ∈ merge n xs ys) : x ∈ xs ∨ x ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [merge] at hm
  | succ n ih =>
    cases xs with
    | nil => exact Or.inr hm
    | cons u us =>
      cases ys with
      | nil => exact Or.inl hm
      | cons v vs =>
        rw [merge] at hm
        simp only [List.mem_cons] at *
        split at hm
        · rcases List.mem_cons.mp hm with h|h
          · exact Or.inl (.inl h)
          exact (ih h).elim (fun hx => .inl (.inr hx)) (fun hy => .inr (.inr hy))
        split at hm
        · rcases List.mem_cons.mp hm with h|h
          · exact Or.inl (.inl h)
          exact (ih h).elim (fun hx => .inl (.inr hx)) (fun hy => .inr (List.mem_cons.mp hy))
        rcases List.mem_cons.mp hm with h|h
        · exact Or.inr (.inl h)
        exact (ih h).elim (fun hx => .inl (List.mem_cons.mp hx)) (fun hy => .inr (.inr hy))

theorem pay_of_merge {a n : Nat} {xs todo : List Nat} (h : Sat xs)
    (he : (merge n xs todo == needed a) = true) : Pay a todo := by
  intro z hz
  rw [← beq_iff_eq.mp he] at hz
  exact (mem_merge hz).imp (fun hx => h hx) id

#print axioms mem_merge
#print axioms pay_of_merge
end RectangularH3.SplitBatch27.Narrow
