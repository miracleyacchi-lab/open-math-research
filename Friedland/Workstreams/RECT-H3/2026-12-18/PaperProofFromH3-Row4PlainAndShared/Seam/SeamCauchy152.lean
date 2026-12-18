import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The actual disjoint-pair specialization of REP §3 (not a genericity
assumption). A free factor can represent spare core labels; all test
directions below are supported on the indicated disjoint pairs. -/
namespace RectangularH3.SmallWide.Deficient152
open LinearMap Submodule
noncomputable section

private theorem cauchy_pair_ne {F : Type*} [Field F] {x y s t : F}
    (xy : x≠y) (st : s≠t) (xs : x≠s) (xt : x≠t) (ys : y≠s) (yt : y≠t) :
    (x-s)⁻¹*(y-t)⁻¹ ≠ (y-s)⁻¹*(x-t)⁻¹ := by
  have hx := sub_ne_zero.mpr xs
  have hX := sub_ne_zero.mpr xt
  have hy := sub_ne_zero.mpr ys
  have hY := sub_ne_zero.mpr yt
  intro h
  field_simp at h
  have he : (x-y)*(s-t)=0 := by linear_combination -h
  exact (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr st)) he

private theorem cauchy_pair_ne_const {F : Type*} [Field F] {x y s : F}
    (xy : x≠y) :
    (y-s)⁻¹ ≠ (x-s)⁻¹ := by
  intro h
  have hxy : y-s=x-s := inv_injective h
  exact xy (by simpa using hxy.symm)

/-- Embed coefficient vectors by placing a scalar on each disjoint pair,
with prescribed weights, and zero on all spare core coordinates. -/
def pairmap {F I E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (w : I → Bool → F) : (I → F) →ₗ[F] ((I → Bool → F) × E) :=
  { toFun := fun x => (fun i j => w i j * x i,0)
    map_add' := fun x y => Prod.ext (by funext i j; exact mul_add _ _ _) (by simp)
    map_smul' := fun f x => Prod.ext (by funext i j; change _ * (f * _) = f * (_ * _); ring) (by simp) }

theorem pairmap_injective {F I E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {w : I → Bool → F} (hn : ∀ i,w i false ≠ 0) :
    Function.Injective (pairmap (E:=E) w) := by
  intro x y h
  funext i
  apply mul_left_cancel₀ (hn i)
  exact congrArg (fun z : ((I → Bool → F) × E) => z.1 i false) h

theorem pairmap_disjoint {F I E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {u w : I→Bool→F}
    (hn : ∀ i,u i false*w i true ≠ u i true*w i false) :
    Disjoint (range (pairmap (E:=E) u)) (range (pairmap (E:=E) w)) := by
  rw [Submodule.disjoint_def]
  rintro z ⟨x,hx⟩ ⟨y,hy⟩
  have hxy := hx.trans hy.symm
  have h0 (i : I) : u i false*x i=w i false*y i :=
    congrArg (fun z : ((I→Bool→F)×E) => z.1 i false) hxy
  have h1 (i : I) : u i true*x i=w i true*y i :=
    congrArg (fun z : ((I→Bool→F)×E) => z.1 i true) hxy
  have hX (i : I) : x i=0 := by
    have hz : (u i false*w i true-u i true*w i false)*x i=0 := by
      linear_combination (w i true)*h0 i - (w i false)*h1 i
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hn i))
  have hX0 : x=0 := funext hX
  rw [←hx,hX0,map_zero]

/-- Marked planes W, D_*W and D_0W have the exact requested pairwise
directness on actual Cauchy coordinates. No triple directness is asserted. -/
theorem literal_cauchy_marked_planes {F I E : Type*} [Field F] [AddCommGroup E] [Module F E]
    (s : I→Bool→F) (a b : F) (hab : a≠b)
    (hp : ∀ i,s i false≠s i true)
    (hA : ∀ i j,s i j≠a) (hB : ∀ i j,s i j≠b) :
    let W := pairmap (E:=E) (fun _ _ => (1:F))
    let A := pairmap (E:=E) (fun i j => (s i j-a)⁻¹)
    let B := pairmap (E:=E) (fun i j => (s i j-b)⁻¹)
    Function.Injective W ∧ Function.Injective A ∧ Function.Injective B ∧
      Disjoint (range W) (range A) ∧ Disjoint (range W) (range B) ∧
      Disjoint (range A) (range B) := by
  dsimp
  refine ⟨pairmap_injective (fun _ => one_ne_zero),
    pairmap_injective (fun i => inv_ne_zero (sub_ne_zero.mpr (hA i false))),
    pairmap_injective (fun i => inv_ne_zero (sub_ne_zero.mpr (hB i false))),
    pairmap_disjoint ?_,pairmap_disjoint ?_,pairmap_disjoint ?_⟩
  · intro i
    simpa using cauchy_pair_ne_const (s := a) (hp i)
  · intro i
    simpa using cauchy_pair_ne_const (s := b) (hp i)
  · intro i
    exact cauchy_pair_ne (hp i) hab (hA i false) (hB i false) (hA i true) (hB i true)

#print axioms literal_cauchy_marked_planes
end
end RectangularH3.SmallWide.Deficient152
