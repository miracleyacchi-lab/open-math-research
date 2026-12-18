import ElevenFullAdaptedWitness

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A V : I → Type*}
  [∀ s, AddCommGroup (A s)] [∀ s, Module ℂ (A s)]
  [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]

def diagonalFrame (f : ∀ s, A s →ₗ[ℂ] V s) :
    (∀ s, A s) →ₗ[ℂ] (∀ s, V s) :=
  LinearMap.pi fun s => (f s).comp (LinearMap.proj s)

theorem diagonalFrame_left_inverse
    (f : ∀ s, A s →ₗ[ℂ] V s)
    (P : ∀ s, V s →ₗ[ℂ] A s)
    (h : ∀ s, (P s).comp (f s) = LinearMap.id) :
    (diagonalFrame P).comp (diagonalFrame f) = LinearMap.id := by
  ext a s
  change P s (f s (a s)) = a s
  exact DFunLike.congr_fun (h s) (a s)

theorem diagonalFrame_injective
    (f : ∀ s, A s →ₗ[ℂ] V s)
    (P : ∀ s, V s →ₗ[ℂ] A s)
    (h : ∀ s, (P s).comp (f s) = LinearMap.id) :
    Function.Injective (diagonalFrame f) := by
  intro a b hab
  have hh := DFunLike.congr_fun (diagonalFrame_left_inverse f P h)
  exact (hh a).symm.trans ((congrArg (diagonalFrame P) hab).trans (hh b))

theorem diagonalFrame_range
    (f : ∀ s, A s →ₗ[ℂ] V s) (v : ∀ s, V s) :
    v ∈ (diagonalFrame f).range ↔ ∀ s, v s ∈ (f s).range := by
  classical
  constructor
  · rintro ⟨a,rfl⟩ s
    exact ⟨a s,rfl⟩
  · intro h
    choose a ha using h
    exact ⟨a,funext ha⟩

theorem concrete_global_marked_injective
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (P : ∀ s, Fin 6 → ConcreteQuotient typ x s →ₗ[ℂ]
      (Fin (blockWidth (typ s)) → ℂ))
    (hP : ∀ s i, (P s i).comp (markedEmbedding typ x s i) = LinearMap.id) :
    ∀ i : Fin 6, Function.Injective
      (diagonalFrame (fun s => markedEmbedding typ x s i)) := by
  intro i
  exact diagonalFrame_injective _ (fun s => P s i) (fun s => hP s i)

#print axioms concrete_global_marked_injective
end RectangularH3.ElevenCore
