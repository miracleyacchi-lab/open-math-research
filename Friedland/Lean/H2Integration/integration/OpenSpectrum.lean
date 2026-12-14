import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace ResearchVerification.Friedland.RectH2.Spectral
open Matrix Filter
open scoped Topology Matrix.Norms.Operator RightActions
noncomputable section
set_option maxHeartbeats 2200000

abbrev Mat (B : Type) := Matrix B B ℂ
abbrev Space (B : Type) := Mat B × (B → ℂ) × Mat B
variable {B : Type} [Fintype B] [DecidableEq B]

def boundary (X : Space B) : Mat B × Mat B := (X.1*X.2.2-diagonal X.2.1*X.1,X.2.2)

theorem solve (a : B → ℂ) (ha : Function.Injective a) (C Y : Mat B) :
    ∃ (S : Mat B) (z : B → ℂ),
      Y+S*diagonal a-(diagonal a*S+diagonal z)=C := by
  let S : Mat B := fun i j => if i=j then 0 else (C i j-Y i j)/(a j-a i)
  refine ⟨S,fun i => Y i i-C i i,?_⟩
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : i=j
  · subst i;simp [S]
  · rw [Matrix.diagonal_apply_ne _ h]
    have hn : a j-a i ≠ 0 := sub_ne_zero.mpr (fun h' => h (ha h').symm)
    simp only [S,if_neg h]
    field_simp
    ring

theorem boundary_open (a : B → ℂ) (ha : Function.Injective a) :
    Filter.map boundary (𝓝 ((1,a,diagonal a) : Space B))=𝓝 (0,diagonal a) := by
  let p : Space B := (1,a,diagonal a)
  let f : Space B →L[ℂ] Mat B := ContinuousLinearMap.fst ℂ _ _
  let g : Space B →L[ℂ] Mat B :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  let d : (B → ℂ) →L[ℂ] Mat B := (Matrix.diagonalLinearMap B ℂ ℂ).toContinuousLinearMap
  let h : Space B →L[ℂ] Mat B := d.comp
    ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
  have hd := (((f.hasStrictFDerivAt (x:=p)).mul' g.hasStrictFDerivAt).sub
    (h.hasStrictFDerivAt.mul' f.hasStrictFDerivAt)).prodMk g.hasStrictFDerivAt
  have he : boundary p=(0,diagonal a) := by simp [boundary,p]
  rw [← he]
  apply hd.map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  rintro ⟨C,Y⟩
  obtain ⟨S,z,hs⟩ := solve a ha C Y
  refine ⟨(S,z,Y),Prod.ext ?_ rfl⟩
  change (1 : Mat B)*Y+S*diagonal a-(diagonal a*S+diagonal z*1)=C
  simpa only [Matrix.one_mul,Matrix.mul_one] using hs
#print axioms boundary_open
end
end ResearchVerification.Friedland.RectH2.Spectral
