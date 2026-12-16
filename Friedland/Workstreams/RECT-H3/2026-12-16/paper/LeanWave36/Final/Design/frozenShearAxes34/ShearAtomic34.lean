import ShearVariableGap34
/-! A small-slack obstruction to proper independent local splittings. -/
namespace RectangularH3.PencilBudget31

theorem strict_total {k n : Nat} (P : List (Nat × Nat))
    (H : ∀ x ∈ P, x.1*k≤n*x.2 ∧ (0<x.1 → x.1*k<n*x.2)) :
    (P.map Prod.fst).sum*k ≤ n*(P.map Prod.snd).sum ∧
    (0<(P.map Prod.fst).sum → (P.map Prod.fst).sum*k < n*(P.map Prod.snd).sum) := by
  induction P with
  | nil => simp
  | cons x P ih =>
    have a := H x (by simp)
    have b := ih (fun y hy => H y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.mul_add]
    omega

/-- A multiplicative inverse of r modulo n and sufficiently small
ceiling slack rule out a split into strictly smaller valid quotas. -/
theorem atomic_quota {N L n r σ u w : Nat} {P : List (Nat × Nat)}
    (hn : 0<n) (hs : r*L+n*r=n*N+σ) (small : (n-1)*σ<L)
    (inv : r*u=n*w+1) (H : Quotas N L n r P) : ∃ x ∈ P, n≤x.1 := by
  apply Classical.byContradiction
  intro bad
  have local_step (x) (hx : x ∈ P) : x.1*r≤n*x.2 ∧ (0<x.1 → x.1*r<n*x.2) := by
    have lt : x.1<n := Nat.lt_of_not_ge (fun h => bad ⟨x,hx,h⟩)
    have hσ := Nat.mul_le_mul_right σ (show x.1≤n-1 by omega)
    have h := slope_round (k:=r) (v:=n) (H.2.2 x hx) (by
      rw [hs,Nat.add_sub_cancel_left]
      omega)
    refine ⟨h,?_⟩
    intro pos
    apply Nat.lt_of_le_of_ne h
    intro e
    have z := congrArg (fun y : Nat => y*u) e
    rw [Nat.mul_assoc,inv,Nat.mul_add,Nat.mul_one,Nat.mul_assoc n, Nat.mul_left_comm x.1 n] at z
    have hlt : x.1*w < x.2*u := Nat.lt_of_mul_lt_mul_left (show n*(x.1*w)<n*(x.2*u) by omega)
    have hl := Nat.mul_le_mul_left n (show x.1*w+1≤x.2*u by omega)
    rw [Nat.mul_add,Nat.mul_one] at hl
    omega
  have k := (strict_total P local_step).2
  rw [H.1] at k
  exact (Nat.not_le_of_gt (k hn)) (Nat.mul_le_mul_left n H.2.1)

#print axioms atomic_quota
end RectangularH3.PencilBudget31
