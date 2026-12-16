import ContactOpen
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.Contact
open MvPolynomial

variable {K A B V : Type*} [Field K] [Fintype A] [Fintype B]
  [AddCommGroup V] [Module K V]

def freshProduct (z : A ⊕ B → K) : A × B → K :=
  fun ij => z (.inl ij.1) * z (.inr ij.2)

theorem generic_fresh_nonzero (Q : (A × B → K) →ₗ[K] K)
    (hQ : Q ≠ 0) : Generic (fun z => Q (freshProduct z) ≠ 0) := by
  classical
  let e (p : A × B) : A × B → K := fun j => if j = p then 1 else 0
  have decomp (v : A × B → K) : v = ∑ p, v p • e p := by
    funext j
    simp [Finset.sum_apply,e]
  have ex : ∃ p, Q (e p) ≠ 0 := by
    by_contra! h
    apply hQ
    apply LinearMap.ext
    intro v
    conv_lhs => rw [decomp v]
    simp [map_sum,h]
  let F : MvPolynomial (A ⊕ B) K :=
    ∑ p, C (Q (e p)) * X (.inl p.1) * X (.inr p.2)
  have heval (z) : eval z F = Q (freshProduct z) := by
    conv_rhs => rw [decomp (freshProduct z)]
    simp only [F,map_sum,map_mul,eval_C,eval_X,map_smul,smul_eq_mul,freshProduct]
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl
  obtain ⟨⟨a,b⟩,hn⟩ := ex
  let z₀ : A ⊕ B → K := Sum.elim (fun i => if i=a then 1 else 0)
    (fun j => if j=b then 1 else 0)
  have hz : freshProduct z₀ = e (a,b) := by
    funext ⟨i,j⟩
    by_cases hi : i=a <;> by_cases hj : j=b <;> simp [freshProduct,z₀,e,hi,hj]
  refine ⟨F,fun hf => hn ?_,fun z h => by change Q (freshProduct z) ≠ 0; rwa [← heval]⟩
  rw [← hz,← heval,hf,map_zero]

/-- Fresh products simultaneously avoid any finite list of proper
linear spaces in a quotient, without independence of the spaces. -/
theorem generic_fresh_avoid {I : Type*} [Fintype I]
    (Q : (A × B → K) →ₗ[K] V) (hQ : Function.Surjective Q)
    (U : I → Submodule K V) (hU : ∀ i, U i ≠ ⊤) :
    Generic (fun z => ∀ i, Q (freshProduct z) ∉ U i) := by
  apply generic_forall
  intro i
  obtain ⟨f,hfn,hf⟩ := (U i).exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr (hU i)) inferInstance
  have hn : f.comp Q ≠ 0 := by
    intro he
    apply hfn
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := hQ v
    exact DFunLike.congr_fun he x
  apply (generic_fresh_nonzero (f.comp Q) hn).mono
  intro z hz hu
  apply hz
  have hm : f (Q (freshProduct z)) ∈ (U i).map f := ⟨_,hu,rfl⟩
  simpa [hf] using hm

#print axioms generic_fresh_avoid
end RectangularH3.Contact
