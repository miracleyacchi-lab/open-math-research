import CoreFanHigherAllProducts212

/-! Exact repeated append invariant for the HIGHER path.
Once every specified block change is certified on a common configuration,
the whole path has a surjective literal quotient with a rank-one kernel
basis. This does not require a separate seed for each new row. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Polynomial

universe u
variable {K I V Q : Type u} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Q] [Module K Q]

def higherOptionRows213 : ((I → V) × V) ≃ₗ[K] (Option I → V) where
  toFun := higherPhysicalRows207
  invFun x := (fun i => x (.some i),x .none)
  left_inv _ := rfl
  right_inv _ := funext fun i => by cases i <;> rfl
  map_add' x y := funext fun i => by cases i <;> rfl
  map_smul' a x := funext fun i => by cases i <;> rfl

def higherRelabelKer213 (f : ((I → V) × V) →ₗ[K] Q) :
    LinearMap.ker f ≃ₗ[K] LinearMap.ker (f.comp (higherOptionRows213 (K:=K)).symm.toLinearMap) where
  toFun x := ⟨higherOptionRows213 (K:=K) x.val,by
    apply LinearMap.mem_ker.mpr
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using
      (LinearMap.mem_ker.mp x.property)⟩
  invFun x := ⟨(higherOptionRows213 (K:=K)).symm x.val,by
    exact x.property⟩
  left_inv x := Subtype.ext ((higherOptionRows213 (K:=K)).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((higherOptionRows213 (K:=K)).apply_symm_apply x.val)
  map_add' x y := by
    apply Subtype.ext
    exact map_add (higherOptionRows213 (K:=K)) x.val y.val
  map_smul' a x := by
    apply Subtype.ext
    exact map_smul (higherOptionRows213 (K:=K)) a x.val

def HigherAllProducts213 (f : (I → V) →ₗ[K] Q) : Prop :=
  Function.Surjective f ∧ ∃ (J : Type u) (B : Basis J K (LinearMap.ker f)),
    ∀ j, ∃ (a : I → K) (v : V), (B j).val = fun i => a i • v

theorem higherAllProducts_step213 [DecidableEq I]
    (f : (I → V) →ₗ[K] Q) (hf : HigherAllProducts213 f)
    (prev donor : I) (A : Module.End K V) (u v : Polynomial K)
    (hs : A.charpoly.Splits) (hz : u*A.charpoly+v*A.charpoly.derivative=1) :
    HigherAllProducts213
      ((higherPlainAppend211 f (higherChange208 prev donor A)).comp
        (higherOptionRows213 (K:=K)).symm.toLinearMap) := by
  obtain ⟨ho,J,B,hB⟩ := hf
  obtain ⟨B',ho',_,hB'⟩ := higherOneBlockAllProducts212 f B ho hB prev donor A u v hs hz
  let e := higherRelabelKer213 (higherPlainAppend211 f (higherChange208 prev donor A))
  refine ⟨ho'.comp (higherOptionRows213 (K:=K)).symm.surjective,_,B'.map e,?_⟩
  intro j
  obtain ⟨a,w,hw⟩ := hB' j
  refine ⟨a,w,?_⟩
  rw [Basis.map_apply]
  exact hw

def HigherRows213 (I : Type u) : ℕ → Type u
  | 0 => I
  | n+1 => Option (HigherRows213 I n)

instance [DecidableEq I] (n : ℕ) : DecidableEq (HigherRows213 I n) := by
  induction n with
  | zero => exact ‹DecidableEq I›
  | succ n ih =>
    change DecidableEq (Option (HigherRows213 I n))
    infer_instance

theorem higherAllProducts_path213 [DecidableEq I]
    (rows : (n : ℕ) → (HigherRows213 I n → V) →ₗ[K] Q)
    (initial : HigherAllProducts213 (rows 0)) (N : ℕ)
    (steps : ∀ n<N,
      ∃ (prev donor : HigherRows213 I n) (A : Module.End K V) (u v : Polynomial K),
        A.charpoly.Splits ∧ u*A.charpoly+v*A.charpoly.derivative=1 ∧
        rows (n+1) = (higherPlainAppend211 (rows n) (higherChange208 prev donor A)).comp
          (higherOptionRows213 (K:=K)).symm.toLinearMap) :
    HigherAllProducts213 (rows N) := by
  have h (n : ℕ) : n≤N → HigherAllProducts213 (rows n) := by
    induction n with
    | zero => intro _; exact initial
    | succ n ih =>
      intro hn
      have hlt : n<N := by omega
      obtain ⟨prev,donor,A,u,v,hs,hz,he⟩ := steps n hlt
      rw [he]
      exact higherAllProducts_step213 (rows n) (ih (by omega)) prev donor A u v hs hz
  exact h N le_rfl

#print axioms higherAllProducts_path213
end RectangularH3.FortyEight.SmallWide
