import X2CoreLocatedStripes0134
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

namespace RectangularH3.X2
open TensorProduct LinearMap

variable {k E V Z I D : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z]

theorem mass_shear_pair_independent_0203 (r : D →₀ k) (δ : D → k)
    [DecidableEq D] :
    LinearIndependent k (fun j : Option D =>
      match j with
      | none => ((1:k),r)
      | some d => ((0:k),Finsupp.single d 1) - δ d • ((1:k),r)) := by
  let o : Option D → k × (D →₀ k) := fun j =>
    match j with
    | none => ((1:k),r)
    | some d => ((0:k),Finsupp.single d 1)
  have hf : LinearIndependent k (o ∘ Option.some) := by
    apply LinearIndependent.of_comp (LinearMap.snd k k (D →₀ k))
    exact Finsupp.linearIndependent_single_one k D
  have hn : o none ∉ Submodule.span k (Set.range (o ∘ Option.some)) := by
    intro hm
    have hk : Submodule.span k (Set.range (o ∘ Option.some)) ≤
        LinearMap.ker (LinearMap.fst k k (D →₀ k)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨d,rfl⟩
      rfl
    exact one_ne_zero (hk hm)
  have ho := (linearIndependent_option (K:=k) (v:=o)).2 ⟨hf, hn⟩
  let c : Option D → k := fun j => j.elim 0 (fun d => -δ d)
  have h := (linearIndependent_add_smul_iff (v:=o) (c:=c) (i:=none) rfl).2 ho
  have he : o + (fun j => c j • o none) = (fun j : Option D =>
      match j with
      | none => ((1:k),r)
      | some d => ((0:k),Finsupp.single d 1) - δ d • ((1:k),r)) := by
    funext j
    cases j with
    | none => change ((1:k),r) + (0:k) • ((1:k),r) = _; rw [zero_smul,add_zero]
    | some d =>
      change ((0:k), Finsupp.single d (1:k)) + (-δ d) • ((1:k),r) =
        ((0:k), Finsupp.single d (1:k)) - δ d • ((1:k),r)
      exact (congrArg (fun u : k × (D →₀ k) => ((0:k), Finsupp.single d (1:k)) + u)
        (neg_smul (δ d) ((1:k),r))).trans (sub_eq_add_neg _ _).symm
  rwa [he] at h


end RectangularH3.X2
#print axioms RectangularH3.X2.mass_shear_pair_independent_0203
