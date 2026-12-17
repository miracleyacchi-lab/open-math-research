import PaperSixCellLayout76
open scoped BigOperators
namespace RectangularH3.Paper
open Module
section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev SixPort76 {b₀ : ℕ} (g : ℕ) (c : SixCell76 b₀) := {i : Fin 6 // sixIncident76 i c} × Fin g

def sixCellTests76 {b₀ g : ℕ} (f : Fin 6 → Fin g → Module.Dual K V) (c : SixCell76 b₀) :
    SixPort76 g c → Module.Dual K V := fun i => f i.1.val i.2

theorem six_cell_tests_independent76 {b₀ g : ℕ} (f : Fin 6 → Fin g → Module.Dual K V)
    (hf : ∀ i, LinearIndependent K (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (Submodule.span K (Set.range (f i))) (Submodule.span K (Set.range (f j))))
    (c : SixCell76 b₀) : LinearIndependent K (sixCellTests76 f c) := by
  classical
  rcases c with c|c
  · have hval (p : SixPort76 g (Sum.inl c : SixCell76 b₀)) : p.1.val=c.1 := p.1.property.symm
    have hEq : sixCellTests76 f (Sum.inl c) = f c.1 ∘ Prod.snd := by
      funext p
      change f p.1.val p.2 = f c.1 p.2
      rw [hval p]
    rw [hEq]
    apply (hf c.1).comp
    intro p q h
    exact Prod.ext (Subtype.ext ((hval p).trans (hval q).symm)) h
  · let A := c.val.1
    let B := c.val.2
    let e : SixPort76 g (Sum.inr c : SixCell76 b₀) → Fin g ⊕ Fin g :=
      fun p => if p.1.val=A then Sum.inl p.2 else Sum.inr p.2
    have hval (p : SixPort76 g (Sum.inr c : SixCell76 b₀)) (hp : p.1.val ≠ A) : p.1.val=B := by
      have h' : A=p.1.val ∨ B=p.1.val := p.1.property
      exact (h'.resolve_left (Ne.symm hp)).symm
    have hEq : sixCellTests76 f (Sum.inr c) = (Sum.elim (f A) (f B)) ∘ e := by
      funext p
      change f p.1.val p.2 = Sum.elim (f A) (f B) (e p)
      by_cases hp : p.1.val=A
      · simp only [e,if_pos hp,Sum.elim_inl,hp]
      · simp only [e,if_neg hp,Sum.elim_inr,hval p hp]
    rw [hEq]
    apply ((hf A).sum_type (hf B) (hd A B c.property)).comp
    intro p q h
    by_cases hp : p.1.val=A <;> by_cases hq : q.1.val=A
    · have hh : p.2=q.2 := Sum.inl.inj (by simpa only [e,if_pos hp,if_pos hq] using h)
      exact Prod.ext (Subtype.ext (hp.trans hq.symm)) hh
    · simp only [e,if_pos hp,if_neg hq,reduceCtorEq] at h
    · simp only [e,if_neg hp,if_pos hq,reduceCtorEq] at h
    · have hh : p.2=q.2 := Sum.inr.inj (by simpa only [e,if_neg hp,if_neg hq] using h)
      exact Prod.ext (Subtype.ext ((hval p hp).trans (hval q hq).symm)) hh

theorem six_exact_cell_cost76 [FiniteDimensional K V] (b₀ g : ℕ)
    (f : Fin 6 → Fin g → Module.Dual K V) (hf : ∀ i, LinearIndependent K (f i))
    (hd : ∀ i j, i ≠ j → Disjoint (Submodule.span K (Set.range (f i))) (Submodule.span K (Set.range (f j)))) :
    finrank K (LinearMap.ker (cellEval76 (SixPort76 (b₀:=b₀) g) (sixCellTests76 f))) +
      6*(b₀+10)*g = Fintype.card (SixCell76 b₀) * finrank K V := by
  simpa only [Fintype.card_fin] using
    marked_cell_cost76 (sixIncident76 (b₀:=b₀)) (b₀+10) g (six_incidence_width76 b₀)
      (sixCellTests76 f) (six_cell_tests_independent76 f hf hd)
end
#print axioms six_exact_cell_cost76
end RectangularH3.Paper
