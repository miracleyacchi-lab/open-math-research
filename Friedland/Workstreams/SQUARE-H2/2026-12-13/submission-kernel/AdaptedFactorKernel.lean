import Mathlib

/-! Basis-adapted quotient identity used for the local pure head
long-arm elimination. It is independent of the finite profiles.
Staged source candidate; no claim of compilation. -/
namespace ResearchVerification.Friedland.SquareH2.AdaptedFactorKernel

section Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Projection along the actual pure factor onto the pivot kernel. -/
def drop (f : V →ₗ[K] K) (y w : V) : V :=
  w-(f w/f y) • y

theorem drop_in_kernel (f : V →ₗ[K] K) (y w : V) (hy : f y≠0) :
    f (drop f y w)=0 := by
  unfold drop
  simp only [map_sub,map_smul,smul_eq_mul]
  field_simp <;> ring

theorem drop_of_kernel (f : V →ₗ[K] K) (y w : V) (hw : f w=0) :
    drop f y w=w := by
  simp [drop,hw]

theorem reconstruct (f : V →ₗ[K] K) (y w : V) :
    drop f y w+(f w/f y) • y=w := by
  simp [drop]

end Linear

section Bilinear

variable {K V W : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Actual own long arms imply the factor-adapted form depends
only on the projected coordinates. Both sides remain unchanged
on the common core whenever its pivot functionals vanish. -/
theorem bilinear_drop (F : V →ₗ[K] W →ₗ[K] K)
    (f : V →ₗ[K] K) (g : W →ₗ[K] K)
    (y u : V) (z v : W)
    (hy : F y=0) (hz : ∀ w : V,F w z=0) :
    F (drop f y u) (drop g z v)=F u v := by
  have hfirst : F (drop f y u)=F u := by
    simp [drop,hy]
  rw [hfirst]
  simp [drop,hz u]

/-- Core cells are untouched by the quotient map. -/
theorem bilinear_on_core (F : V →ₗ[K] W →ₗ[K] K)
    (f : V →ₗ[K] K) (g : W →ₗ[K] K)
    (y u : V) (z v : W) (hu : f u=0) (hv : g v=0) :
    F (drop f y u) (drop g z v)=F u v := by
  rw [drop_of_kernel f y u hu,drop_of_kernel g z v hv]

end Bilinear

#print axioms drop_in_kernel
#print axioms drop_of_kernel
#print axioms reconstruct
#print axioms bilinear_drop
#print axioms bilinear_on_core
end ResearchVerification.Friedland.SquareH2.AdaptedFactorKernel
