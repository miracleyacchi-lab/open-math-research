import ResearchVerification.Friedland.SquareH2.HeadCoreSupport

/-! Common-core block elimination in arbitrary finite-dimensional
linear spaces. Local border rows and core coupling share exactly one
core unknown. Compatibility maps may be any checked row combinations;
no generic relative-image or independence hypothesis is inferred. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCoreSchur

variable {K H V W B E S : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup B] [Module K B] [AddCommGroup E] [Module K E]
  [AddCommGroup S] [Module K S]

theorem zero_of_compatibility
    (core : V →ₗ[K] W) (border : H → B →ₗ[K] E)
    (coupling : H → V →ₗ[K] E) (compat : H → E →ₗ[K] S)
    (hborder : ∀ b, Function.Injective (border b))
    (hcompat : ∀ b (w : B), compat b (border b w)=0)
    (hjoint : ∀ v : V, core v=0 →
      (∀ b, compat b (coupling b v)=0) → v=0)
    (v : V) (w : H → B) (hc : core v=0)
    (hl : ∀ b, border b (w b)+coupling b v=0) :
    v=0 ∧ ∀ b,w b=0 := by
  have hv : v=0 := hjoint v hc (by
    intro b
    have he := congrArg (compat b) (hl b)
    simpa only [map_add,map_zero,hcompat b (w b),zero_add] using he)
  refine ⟨hv,?_⟩
  intro b
  apply hborder b
  simpa [hv] using hl b

/-- A convenient formulation when the actual compatibility maps have
already been composed with the coupling maps. -/
theorem zero_of_stack
    (core : V →ₗ[K] W) (border : H → B →ₗ[K] E)
    (coupling : H → V →ₗ[K] E) (compat : H → E →ₗ[K] S)
    (stack : V →ₗ[K] (W × (H → S)))
    (hborder : ∀ b, Function.Injective (border b))
    (hcompat : ∀ b (w : B), compat b (border b w)=0)
    (hstack : ∀ v, stack v=(core v,fun b => compat b (coupling b v)))
    (hinj : Function.Injective stack)
    (v : V) (w : H → B) (hc : core v=0)
    (hl : ∀ b, border b (w b)+coupling b v=0) :
    v=0 ∧ ∀ b,w b=0 := by
  apply zero_of_compatibility core border coupling compat hborder hcompat _ v w hc hl
  intro u hu hs
  apply hinj
  rw [map_zero,hstack,hu]
  simp [hs]

#print axioms zero_of_compatibility
#print axioms zero_of_stack

end ResearchVerification.Friedland.SquareH2.HeadCoreSchur
