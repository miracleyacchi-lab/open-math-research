import ThirdG7ActualStackedPivot1703

namespace RectangularH3.ThirdG9
open Matrix
variable {K I P Q S : Type*} [Field K] [Fintype I] [Fintype Q] [Fintype P]
  [Fintype S] [DecidableEq I] [DecidableEq S]

omit [Fintype P] [Fintype Q] [Fintype S] [DecidableEq S] in
theorem g7_stacked_kernel_readback (M : Matrix Q I K) (p : P → I) (x : I → K) :
    x ∈ (g7LiteralStacked M p).ker ↔ g7StackRows M p *ᵥ x = 0 := by
  rw [g7_stack_rows_read, LinearMap.mem_ker]
  change ((x ∘ p, M *ᵥ x) = 0 ↔ _)
  constructor
  · intro h
    have hL : x ∘ p = 0 := congrArg Prod.fst h
    have hR : M *ᵥ x = 0 := congrArg Prod.snd h
    rw [hL,hR]
    funext j
    cases j <;> rfl
  · intro h
    exact Prod.ext (funext fun j => congrFun h (.inl j))
      (funext fun j => congrFun h (.inr j))

/-- The exact coordinate restriction, not an arbitrary equal-dimension
linear equivalence, is a linear chart on this original representative. -/
noncomputable def g7ActualStackedLinearChart (M : Matrix Q I K) (p : P → I)
    (r : S → P ⊕ Q) (c : S ↪ I)
    (hr : (g7StackRows M p).rank = Fintype.card S)
    (hd : ((g7StackRows M p).submatrix r c).det ≠ 0) :
    (g7LiteralStacked M p).ker ≃ₗ[K] ({j // j ∉ Set.range c} → K) := by
  classical
  let e0 : (g7LiteralStacked M p).ker ≃ {x // g7StackRows M p *ᵥ x = 0} :=
    Equiv.subtypeEquivRight (g7_stacked_kernel_readback M p)
  let e := e0.trans (actualOriginalCentreChart _ r c c.injective hr hd)
  let f : (g7LiteralStacked M p).ker →ₗ[K] ({j // j ∉ Set.range c} → K) :=
    { toFun := fun x j => x.val j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : (f : (g7LiteralStacked M p).ker → _) = e := by
    funext x j
    rfl
  exact LinearEquiv.ofBijective f (he.symm ▸ e.bijective)

theorem g7_actual_stacked_linear_coord (M : Matrix Q I K) (p : P → I)
    (r : S → P ⊕ Q) (c : S ↪ I)
    (hr : (g7StackRows M p).rank = Fintype.card S)
    (hd : ((g7StackRows M p).submatrix r c).det ≠ 0)
    (x : (g7LiteralStacked M p).ker) (j : {j // j ∉ Set.range c}) :
    g7ActualStackedLinearChart M p r c hr hd x j = x.val j.val := rfl

#print axioms g7_actual_stacked_linear_coord
end RectangularH3.ThirdG9
