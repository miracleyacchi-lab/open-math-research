import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The kernel of the blockwise third quotient is filled by the literal
removed-label fibers. Also assemble independently certified ordinary
corrections into one matrix acting on the same ordinary bank. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix Submodule
noncomputable section

variable {F G C : Type*} [Field F] [Fintype G] [DecidableEq G]
variable {V : G→Type*} [∀ g,AddCommGroup (V g)] [∀ g,Module F (V g)]
variable {J : G→Type*}

def thirdFiberSlice (g : G) : (G×C→F) →ₗ[F] (C→F) :=
  LinearMap.pi fun c => LinearMap.proj (g,c)

def thirdFiberEmbed (g : G) : (C→F) →ₗ[F] (G×C→F) :=
  LinearMap.pi fun p => if p.1=g then LinearMap.proj p.2 else 0

def blockThirdQuotient (Q : ∀ g,(C→F) →ₗ[F] V g) :
    (G×C→F) →ₗ[F] ((g : G) → V g) :=
  LinearMap.pi fun g => (Q g).comp (thirdFiberSlice g)

theorem third_kernel_covered (Q : ∀ g,(C→F) →ₗ[F] V g)
    (Z : ∀ g,J g → C→F)
    (hZ : ∀ g,LinearMap.ker (Q g)=span F (Set.range (Z g)))
    (S : Submodule F (G×C→F))
    (hS : ∀ g j,thirdFiberEmbed g (Z g j)∈S) :
    LinearMap.ker (blockThirdQuotient Q)≤S := by
  intro x hx
  have hxQ := LinearMap.mem_ker.mp hx
  have hxS (g : G) : thirdFiberEmbed g (thirdFiberSlice g x)∈S := by
    have hsub : span F (Set.range (Z g))≤S.comap (thirdFiberEmbed g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact hS g j
    apply hsub
    rw [← hZ]
    exact LinearMap.mem_ker.mpr (congrFun hxQ g)
  have hrepr : x=∑ g,thirdFiberEmbed g (thirdFiberSlice g x) := by
    funext p
    rw [Finset.sum_apply]
    change x p = ∑ g,(if p.1=g then LinearMap.proj p.2 else 0)
      (thirdFiberSlice g x)
    rw [Finset.sum_eq_single p.1]
    · simp [thirdFiberSlice]
    · intro g _ hg
      simp [hg.symm]
    · intro h
      exact False.elim (h (Finset.mem_univ p.1))
  rw [hrepr]
  exact Submodule.sum_mem S fun g _ => hxS g

variable {K I H D : Type*} [Fintype I] [Fintype H]

omit [Fintype G] [DecidableEq G] in
theorem ordinary_correction_matrix (O : Matrix K I F) (B : Matrix K H F)
    (W : Matrix H D F)
    (h : ∀ d : D, (B*W).col d ∈ LinearMap.range O.mulVecLin) :
    ∃ R : Matrix I D F,O*R=B*W := by
  choose x hx using fun d => (LinearMap.mem_range.mp (h d))
  refine ⟨Matrix.of fun i j => x j i,?_⟩
  ext i d
  exact congrFun (hx d) i

#print axioms third_kernel_covered
#print axioms ordinary_correction_matrix
end
end RectangularH3.FirstAxes.SixOne
