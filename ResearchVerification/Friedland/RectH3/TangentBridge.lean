import ResearchVerification.Friedland.RectH3.ExactTarget
import ResearchVerification.Friedland.GroupedCollisionGlue

/-! Use the existing literal three-arm tangent, not independently
chosen entries or a relaxed quotient. All factors are chosen before
the target tensor. The bridge is independent of allocation methods. -/
namespace ResearchVerification.Friedland.RectH3

open GroupedCollisionGlue
open scoped BigOperators

abbrev Row (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev Col (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

theorem complex_of_surjective {a b c r : ℕ}
    (X : Fin r → Fin a → ℂ) (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ)
    (h : Function.Surjective (tangent X Y Z).mulVec) :
    ComplexWitness a b c r := by
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨w,hw⟩ := h (fun q : Row a b c => T q.1 q.2.1 q.2.2)
  refine ⟨fun t i => w (t,.inl i),fun t j => w (t,.inr (.inl j)),
    fun t k => w (t,.inr (.inr k)),?_⟩
  intro i j k
  exact (congrFun hw (i,j,k)).symm.trans (matrix_action X Y Z w i j k)

theorem surjective_of_complex {a b c r : ℕ} (h : ComplexWitness a b c r) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      Function.Surjective (tangent X Y Z).mulVec := by
  obtain ⟨X,Y,Z,hspan⟩ := h
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨u,v,w,hT⟩ := hspan (fun i j k => T (i,j,k))
  let q : Col a b c r → ℂ := fun (t,s) => s.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨q,?_⟩
  funext ⟨i,j,k⟩
  rw [matrix_action]
  exact (hT i j k).symm

theorem bounded_of_surjective {a b c r : ℕ}
    (X : Fin r → Fin a → ℂ) (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ)
    (h : Function.Surjective (tangent X Y Z).mulVec) :
    BoundedWitness a b c r :=
  bounded_of_complex (complex_of_surjective X Y Z h)

theorem bounded_of_conormal_zero {a b c r : ℕ}
    (X : Fin r → Fin a → ℂ) (Y : Fin r → Fin b → ℂ) (Z : Fin r → Fin c → ℂ)
    (h : ∀ F : Row a b c → ℂ, Conormal X Y Z F → F = 0) :
    BoundedWitness a b c r :=
  bounded_of_complex ⟨X,Y,Z,spans_of_conormal_zero X Y Z h⟩

/-- A direct target interface for any future geometric/routing proof.
The surjectivity premise is explicit and is NOT established here. -/
theorem exact_of_literal_surjectivity
    (h : ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
      ∃ X : Fin (expected a b c) → Fin a → ℂ,
      ∃ Y : Fin (expected a b c) → Fin b → ℂ,
      ∃ Z : Fin (expected a b c) → Fin c → ℂ,
        Function.Surjective (tangent X Y Z).mulVec) : H3Exact := by
  intro a b c ha hab hbc hc
  obtain ⟨X,Y,Z,hT⟩ := h a b c ha hab hbc hc
  exact bounded_of_surjective X Y Z hT

#print axioms complex_of_surjective
#print axioms surjective_of_complex
#print axioms bounded_of_surjective
#print axioms bounded_of_conormal_zero
#print axioms exact_of_literal_surjectivity

end ResearchVerification.Friedland.RectH3
