import HPivot

namespace RectangularH3.OneSided
variable {K A B C D I : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

theorem eval_of_section (P : C →ₗ[K] D) (S : D →ₗ[K] C)
    (hS : Function.RightInverse S P) (F : C →ₗ[K] K)
    (hf : ∀ c, P c=0 → F c=0) (c : C) : F c = F (S (P c)) := by
  have h : P (c-S (P c)) = 0 := by simp [hS (P c)]
  exact sub_eq_zero.mp (by simpa using hf (c-S (P c)) h)

theorem plane_pivot_quotient (F : Probes K A B C)
    {u v : A} {s : I → K} (hs : Function.Injective s)
    {y : I → B} {z : I → C}
    (h : Annihilates F (fun i => u+s i • v) y z)
    (hy : Submodule.span K (Set.range y) = ⊤)
    (P : C →ₗ[K] D) (S : D →ₗ[K] C)
    (hS : Function.RightInverse S P)
    (hz : P.ker ≤ Submodule.span K (Set.range z)) :
    ∀ b c, F v b c = F v b (S (P c)) ∧ F u b c = F u b (S (P c)) := by
  intro b c
  exact ⟨eval_of_section P S hS (F v b)
    (fun t ht => (plane_pivot_span F hs h hy b t (hz ht)).1) c,
    eval_of_section P S hS (F u b)
    (fun t ht => (plane_pivot_span F hs h hy b t (hz ht)).2) c⟩

#print axioms plane_pivot_quotient
end RectangularH3.OneSided
