import ElevenReserveKernelGenerators

namespace RectangularH3.ElevenCore

/-- The graph generator has a single column factor, including when
the base row coefficient is zero (a complementary basis vector). -/
theorem reserve_product_generator {R C : Type*}
    (a : R → ℂ) (v : C → ℂ) :
    ∃ x : Option R → ℂ, ∀ r c,
      x r * v c = Option.elim r (v c) (fun i => a i * v c) := by
  refine ⟨fun r => Option.elim r 1 a, ?_⟩
  intro r c
  cases r <;> simp

/-- A prescribed graph basis is a product family, not merely a
family of vectors in the kernel. -/
theorem reserve_product_family {R C J : Type*}
    (a : J → R → ℂ) (v : J → C → ℂ) :
    ∀ j, ∃ x : Option R → ℂ, ∃ y : C → ℂ,
      (fun r c => Option.elim r (v j c) (fun i => a j i * v j c)) =
        (fun r c => x r * y c) := by
  intro j
  obtain ⟨x,hx⟩ := reserve_product_generator (a j) (v j)
  exact ⟨x,v j,funext fun r => funext fun c => (hx r c).symm⟩

end RectangularH3.ElevenCore
