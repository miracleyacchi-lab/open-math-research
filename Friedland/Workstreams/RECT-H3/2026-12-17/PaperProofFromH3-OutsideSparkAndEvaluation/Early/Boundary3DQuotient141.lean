import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Quotient spaces of genuine 3D BOUNDARY column forms. Own first
and second arms kill the two prescribed lines, and only those lines.
The remaining scalar pair conditions thus live on their actual quotient. -/
namespace RectangularH3.OddBoundary141

open Submodule Module
open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

abbrev Forms3 (A B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] :=
  A →ₗ[ℂ] B →ₗ[ℂ] ℂ

def atFirst (a : A) : Forms3 A B →ₗ[ℂ] (B →ₗ[ℂ] ℂ) where
  toFun F := F a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def atSecond (b : B) : Forms3 A B →ₗ[ℂ] (A →ₗ[ℂ] ℂ) where
  toFun F := F.flip b
  map_add' := by intros; ext; rfl
  map_smul' := by intros; ext; rfl

def scalarEval (a : A) (b : B) : Forms3 A B →ₗ[ℂ] ℂ where
  toFun F := F a b
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- The own first-coordinate and second-coordinate arms of the column. -/
def OwnBoth (a : A) (b : B) : Submodule ℂ (Forms3 A B) :=
  (atFirst a).ker ⊓ (atSecond b).ker

@[simp] theorem mem_ownBoth {a : A} {b : B} {F : Forms3 A B} :
    F ∈ OwnBoth a b ↔ F a = 0 ∧ F.flip b = 0 := by
  simp only [OwnBoth,Submodule.mem_inf,LinearMap.mem_ker]
  rfl

/-- Ordinary bilinear forms on the two *actual* quotient axes represent
exactly the forms killed by the two own tangent arms. -/
noncomputable def ownBothQuotientEquiv (a : A) (b : B) :
    Forms3 (A ⧸ ℂ ∙ a) (B ⧸ ℂ ∙ b) ≃ₗ[ℂ] OwnBoth a b := by
  let pull : Forms3 (A ⧸ ℂ ∙ a) (B ⧸ ℂ ∙ b) →ₗ[ℂ] Forms3 A B :=
    { toFun := fun F => F.compl₁₂ (ℂ ∙ a).mkQ (ℂ ∙ b).mkQ
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  have hz₁ : (ℂ ∙ a : Submodule ℂ A).mkQ a=0 := by simp [Submodule.mem_span_singleton_self]
  have hz₂ : (ℂ ∙ b : Submodule ℂ B).mkQ b=0 := by simp [Submodule.mem_span_singleton_self]
  let lift : Forms3 (A ⧸ ℂ ∙ a) (B ⧸ ℂ ∙ b) →ₗ[ℂ] OwnBoth a b :=
    LinearMap.codRestrict (OwnBoth a b) pull (fun F => by
      rw [mem_ownBoth]
      constructor
      · apply LinearMap.ext
        intro y
        change F ((ℂ ∙ a).mkQ a) ((ℂ ∙ b).mkQ y)=0
        rw [hz₁,map_zero,LinearMap.zero_apply]
      · apply LinearMap.ext
        intro x
        change F ((ℂ ∙ a).mkQ x) ((ℂ ∙ b).mkQ b)=0
        rw [hz₂,map_zero])
  apply LinearEquiv.ofBijective lift
  constructor
  · intro F G hFG
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨x',rfl⟩ := (ℂ ∙ a : Submodule ℂ A).mkQ_surjective x
    obtain ⟨y',rfl⟩ := (ℂ ∙ b : Submodule ℂ B).mkQ_surjective y
    have hh := congrArg (fun F : OwnBoth a b => F.val x' y') hFG
    exact hh
  · rintro ⟨F,hF⟩
    obtain ⟨hx,hy⟩ := mem_ownBoth.mp hF
    have hA : (ℂ ∙ a : Submodule ℂ A)≤F.ker := by
      rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
      exact hx
    have hB : (ℂ ∙ b : Submodule ℂ B)≤F.flip.ker := by
      rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
      exact hy
    refine ⟨F.liftQ₂ (ℂ ∙ a) (ℂ ∙ b) hA hB,?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact LinearMap.liftQ₂_mk hA hB x y

/-- The available dimension before the remaining scalar pair equations,
allowing arbitrary finite dimensions in both axes. -/
theorem ownBoth_finrank [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {a : A} {b : B} (ha : a≠0) (hb : b≠0) :
    finrank ℂ (OwnBoth a b)=(finrank ℂ A-1)*(finrank ℂ B-1) := by
  rw [← (ownBothQuotientEquiv a b).finrank_eq]
  rw [Module.finrank_linearMap,Module.finrank_linearMap_self,
    Submodule.finrank_quotient,Submodule.finrank_quotient,finrank_span_singleton ha,finrank_span_singleton hb]

/-- The scalar pair equations of the column after taking (or before
needing any) quotients. -/
def pairEval {I : Type*} (x : I→A) (y : I→B) : Forms3 A B →ₗ[ℂ] (I→ℂ) :=
  LinearMap.pi fun i => scalarEval (x i) (y i)

@[simp] theorem pairEval_apply {I : Type*} (x : I→A) (y : I→B) (F : Forms3 A B) (i : I) :
    pairEval x y F i=F (x i) (y i) := rfl

/-- Pullback along the actual line quotients commutes with every
remaining scalar pair equation in the marked column. -/
theorem ownQuotient_pair_eval {I : Type*} (a : A) (b : B) (x : I→A) (y : I→B)
    (F : Forms3 (A ⧸ ℂ ∙ a) (B ⧸ ℂ ∙ b)) (i : I) :
    pairEval x y ((ownBothQuotientEquiv a b F).val) i =
      pairEval (fun j => (ℂ ∙ a).mkQ (x j)) (fun j => (ℂ ∙ b).mkQ (y j)) F i := rfl

/-- Exact rank-nullity for the W or H column once its list of scalar
pair tests is surjective. It is not a generic-position theorem. -/
theorem residual_finrank_of_surj {I : Type*} [Fintype I]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] (x : I→A) (y : I→B)
    (h : Function.Surjective (pairEval x y)) :
    finrank ℂ (pairEval x y).ker = finrank ℂ A*finrank ℂ B-Fintype.card I := by
  have hr := (pairEval x y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,Module.finrank_pi_fintype,
    Module.finrank_linearMap,Module.finrank_linearMap_self] at hr
  simp at hr
  omega

#print axioms ownBothQuotientEquiv
#print axioms ownBoth_finrank
#print axioms ownQuotient_pair_eval
#print axioms residual_finrank_of_surj
end RectangularH3.OddBoundary141
