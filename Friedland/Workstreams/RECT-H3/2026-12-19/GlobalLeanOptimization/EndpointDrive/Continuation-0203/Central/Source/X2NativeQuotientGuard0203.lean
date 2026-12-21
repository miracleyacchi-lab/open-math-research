import X2LiteralDonor0134
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace RectangularH3.X2

variable {K B E C F I₀ J₀ I J : Type*} [Field K]

private theorem relabel_range0203 {L V : Type*} (e : Equiv.Perm L) (f : L → V) :
    Set.range (f ∘ e.symm)=Set.range f := by
  ext x
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨e.symm l,rfl⟩
  · rintro ⟨l,rfl⟩
    exact ⟨e l,by simp⟩

theorem native_owner_y_span_relabel0203
    (D : LiteralDonor0134 K B E I₀ J₀) (π : Equiv.Perm B) :
    Submodule.span K (Set.range (D.relabel π).y)=Submodule.span K (Set.range D.y) := by
  apply congrArg (Submodule.span K)
  exact relabel_range0203 (ownerSitePerm0134 π) D.y

theorem native_owner_z_span_relabel0203
    (D : LiteralDonor0134 K B E I₀ J₀) (π : Equiv.Perm B) :
    Submodule.span K (Set.range (D.relabel π).z)=Submodule.span K (Set.range D.z) := by
  apply congrArg (Submodule.span K)
  exact relabel_range0203 (ownerSitePerm0134 π) D.z

theorem native_owner_y_independent_relabel0203
    (D : LiteralDonor0134 K B E I₀ J₀) (π : Equiv.Perm B)
    (h : LinearIndependent K D.y) :
    LinearIndependent K (D.relabel π).y :=
  h.comp (ownerSitePerm0134 (E:=E) π).symm (ownerSitePerm0134 (E:=E) π).symm.injective

/-- Both blocks in the physical used-third family move in their own
owners, with their original order retained as a tagged disjoint sum. -/
theorem native_used_z_independent_relabel0203
    (D : LiteralDonor0134 K B E I₀ J₀) (D' : LiteralDonor0134 K C F I₀ J₀)
    (π : Equiv.Perm B) (τ : Equiv.Perm C)
    (h : LinearIndependent K (Sum.elim D.z D'.z)) :
    LinearIndependent K (Sum.elim (D.relabel π).z (D'.relabel τ).z) := by
  let e : Equiv.Perm ((B ⊕ E) ⊕ (C ⊕ F)) :=
    Equiv.sumCongr (ownerSitePerm0134 π) (ownerSitePerm0134 τ)
  have hEq : (Sum.elim D.z D'.z) ∘ e.symm =
      Sum.elim (D.relabel π).z (D'.relabel τ).z := by
    funext l
    cases l <;> rfl
  rw [← hEq]
  exact h.comp e.symm e.symm.injective

/-- At one actual receiver the quotient kernels are computed from the
full original mark sets, not from projected columns or only basic marks.
The third factor removes the same two actual owner blocks. -/
structure NativeQuotGuard0203
    (D : LiteralDonor0134 K B E I₀ J₀) (Prev : LiteralDonor0134 K C F I₀ J₀)
    (P : (I₀ → K) →ₗ[K] (I → K)) (Q : (J₀ → K) →ₗ[K] (J → K)) : Prop where
  hP : Function.Surjective P
  hQ : Function.Surjective Q
  hY : LinearIndependent K D.y
  hZ : LinearIndependent K (Sum.elim D.z Prev.z)
  kerY : LinearMap.ker P=Submodule.span K (Set.range D.y)
  kerZ : LinearMap.ker Q=
    Submodule.span K (Set.range D.z) ⊔ Submodule.span K (Set.range Prev.z)

theorem native_quot_guard_relabel0203
    {D : LiteralDonor0134 K B E I₀ J₀} {Prev : LiteralDonor0134 K C F I₀ J₀}
    {P : (I₀ → K) →ₗ[K] (I → K)} {Q : (J₀ → K) →ₗ[K] (J → K)}
    (π : Equiv.Perm B) (τ : Equiv.Perm C)
    (hg : NativeQuotGuard0203 D Prev P Q) :
    NativeQuotGuard0203 (D.relabel π) (Prev.relabel τ) P Q := by
  refine ⟨hg.hP,hg.hQ,native_owner_y_independent_relabel0203 D π hg.hY,
    native_used_z_independent_relabel0203 D Prev π τ hg.hZ, ?_,?_⟩
  · rw [native_owner_y_span_relabel0203]
    exact hg.kerY
  · rw [native_owner_z_span_relabel0203,native_owner_z_span_relabel0203]
    exact hg.kerZ

#print axioms native_owner_y_span_relabel0203
#print axioms native_owner_z_span_relabel0203
#print axioms native_used_z_independent_relabel0203
#print axioms native_quot_guard_relabel0203

end RectangularH3.X2
