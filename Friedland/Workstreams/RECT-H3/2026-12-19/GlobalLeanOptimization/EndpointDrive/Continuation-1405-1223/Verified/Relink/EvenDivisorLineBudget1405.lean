import Mathlib.LinearAlgebra.Dual.Lemmas
import EvenDivisorTwoConditions1302
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix

/-- Actual rank-one residual dimension bound in §6.160. The previous
third-factor points that see θ span S; all retained forms vanish there.
Coordinate projection embeds the entire residual D into the dual
annihilator of that same S. -/
theorem common_line_dimension1405 {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {k : ℕ} (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (θ : Fin k→ℂ) (i : Fin k) (hi:θ i≠0)
    (hline : ∀ (F : D) x,∃ c : ℂ,F.val x=c • θ)
    (S : Submodule ℂ V) (hzero : ∀ (F : D) x, x∈S → F.val x=0) :
    Module.finrank ℂ D+Module.finrank ℂ S≤Module.finrank ℂ V := by
  let A : D →ₗ[ℂ] S.dualAnnihilator :=
    { toFun:=fun F=>⟨(LinearMap.proj i).comp F.val,by
        rw [Submodule.mem_dualAnnihilator]
        intro x hx
        simp [hzero F x hx]⟩
      map_add':=by intro F G;apply Subtype.ext;ext x;simp
      map_smul':=by intro c F;apply Subtype.ext;ext x;simp }
  have hA : Function.Injective A := by
    intro F G h
    apply Subtype.ext
    ext x j
    have hh := congrArg (fun H:S.dualAnnihilator=>H.val x) h
    change F.val x i=G.val x i at hh
    obtain ⟨c,hc⟩:=hline F x
    obtain ⟨d,hd⟩:=hline G x
    rw [hc,hd] at hh
    change c*θ i=d*θ i at hh
    have he : c=d := mul_right_cancel₀ hi hh
    rw [hc,hd,he]
  have hdim:=LinearMap.finrank_le_finrank_of_injective hA
  have he:=Subspace.finrank_add_finrank_dualAnnihilator_eq S
  omega

/-- The ordinary two tests kill the full evaluated vector at every
point whose ordinary rows do not both annihilate the common line.
This supplies S from the actual good third-factor points. -/
theorem common_line_zero_on_good1405 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {k n : ℕ} (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (θ : Fin k→ℂ)
    (hline : ∀ (F : D) x,∃ c : ℂ,F.val x=c • θ)
    (P Q : W →ₗ[ℂ] (Fin k→ℂ)) (z:Fin n→V) (y:Fin n→W)
    (hTests : ∀ (F : D) j,dotProduct (F.val (z j)) (P (y j))=0 ∧
      dotProduct (F.val (z j)) (Q (y j))=0)
    (good : Finset (Fin n))
    (hg : ∀ j∈good,dotProduct θ (P (y j))≠0 ∨ dotProduct θ (Q (y j))≠0) :
    ∀ (F : D) x, x∈Submodule.span ℂ (z '' (↑good : Set (Fin n))) → F.val x=0 := by
  intro F x hx
  have hspan : Submodule.span ℂ (z '' (↑good : Set (Fin n)))≤LinearMap.ker F.val := by
    rw [Submodule.span_le]
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨c,hc⟩:=hline F (z j)
    have ht:=hTests F j
    rw [hc,smul_dotProduct,smul_dotProduct] at ht
    change c*dotProduct θ (P (y j))=0 ∧ c*dotProduct θ (Q (y j))=0 at ht
    have hc0 : c=0 := by
      rcases hg j hj with h|h
      · exact (mul_eq_zero.mp ht.1).resolve_right h
      · exact (mul_eq_zero.mp ht.2).resolve_right h
    change F.val (z j)=0
    simp [hc,hc0]
  exact hspan hx

#print axioms common_line_dimension1405
#print axioms common_line_zero_on_good1405
end RectangularH3.EvenDivisor
