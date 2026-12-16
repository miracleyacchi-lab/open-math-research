import HPivot

namespace RectangularH3.OneSided
open scoped BigOperators
variable {K A B C I : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

theorem erase_second_pivot (F : Probes K A B C)
    {u v : A} {s : I → K} {y : I → B} {z : I → C}
    (h : Annihilates F (fun i => u+s i • v) y z)
    (hy : Submodule.span K (Set.range y) = ⊤)
    (hv : ∀ b c, F v b c = 0) : ∀ b c, F u b c = 0 := by
  intro b c
  have hb : b ∈ Submodule.span K (Set.range y) := by
    rw [hy]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i,rfl⟩
    simpa [hv] using h.armC i c
  · simp
  · intro x y _ _ hx hy
    simp [hx,hy]
  · intro r x _ hx
    simp [hx]

theorem radial_coordinate (F : Probes K A B C) {u v : A}
    {s : I → K} {y : I → B} {z : I → C}
    (h : Annihilates F (fun i => u+s i • v) y z)
    (i : I) (c : C) : F u (y i) c = -(s i * F v (y i) c) := by
  have hh := h.armC i c
  simpa [add_eq_zero_iff_eq_neg] using hh

#print axioms erase_second_pivot
#print axioms radial_coordinate
end RectangularH3.OneSided
