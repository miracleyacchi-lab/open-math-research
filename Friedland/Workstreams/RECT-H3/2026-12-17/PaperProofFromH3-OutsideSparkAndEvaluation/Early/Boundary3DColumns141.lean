import Boundary3DQuotient141

/-! Literal own/exterior tangent tests in the 3D BOUNDARY block. The
third vectors of the marked owners are coordinate vectors, and every
exterior label has just its second-factor arm inside this block. -/
namespace RectangularH3.OddBoundary141

open Module Submodule
open scoped BigOperators

variable {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

abbrev BlockColumns (A B I D : Type*) [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] := (I ⊕ D) → Forms3 A B

/-- One actual exterior arm evaluated against the list of columns. A
single foreign mark controls the linearly combined column. -/
def exteriorArm {I D : Type*} [Fintype I] [Fintype D] (x : A) (z : I⊕D→ℂ)
    (F : BlockColumns A B I D) : B →ₗ[ℂ] ℂ :=
  ∑ j, z j • F j x

@[simp] theorem exteriorArm_apply {I D : Type*} [Fintype I] [Fintype D]
    (x : A) (z : I⊕D→ℂ) (F : BlockColumns A B I D) (b : B) :
    exteriorArm x z F b = ∑ j, z j*F j x b := by
  simp [exteriorArm,LinearMap.sum_apply,smul_eq_mul]

/-- Actual first, second, and third arms of the owners, followed by the
foreign second arms. The first and second arms occupy only the marked
third column of their owner. -/
def LiteralBlockAnn {I D P : Type*} [Fintype I] [Fintype D]
    (x : I→A) (y : I→B) (xo : P→A) (zo : P→(I⊕D→ℂ))
    (F : BlockColumns A B I D) : Prop :=
  (∀ i a, F (.inl i) a (y i)=0) ∧
  (∀ i b, F (.inl i) (x i) b=0) ∧
  (∀ i j, F j (x i) (y i)=0) ∧
  (∀ p b, ∑ j, zo p j*F j (xo p) b=0)

/-- Paper W/Hᵢ columns, with exact equality to the literal annihilator. -/
theorem literalBlockAnn_iff_columns {I D P : Type*} [Fintype I] [Fintype D]
    {x : I→A} {y : I→B} {xo : P→A} {zo : P→(I⊕D→ℂ)} {F : BlockColumns A B I D} :
    LiteralBlockAnn x y xo zo F ↔
      (∀ j, F j∈(pairEval x y).ker) ∧
      (∀ i, F (.inl i)∈OwnBoth (x i) (y i)) ∧
      (∀ p, exteriorArm (xo p) (zo p) F=0) := by
  constructor
  · rintro ⟨hfirst,hsecond,hthird,hout⟩
    refine ⟨?_,?_,?_⟩
    · intro j
      apply LinearMap.mem_ker.mpr
      funext i
      exact hthird i j
    · intro i
      rw [mem_ownBoth]
      exact ⟨LinearMap.ext (hsecond i),LinearMap.ext (hfirst i)⟩
    · intro p
      apply LinearMap.ext
      intro b
      simpa only [exteriorArm_apply,LinearMap.zero_apply] using hout p b
  · rintro ⟨hthird,hown,hout⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i a
      exact LinearMap.congr_fun (mem_ownBoth.mp (hown i)).2 a
    · intro i b
      exact LinearMap.congr_fun (mem_ownBoth.mp (hown i)).1 b
    · intro i j
      exact congrFun (LinearMap.mem_ker.mp (hthird j)) i
    · intro p b
      simpa only [exteriorArm_apply,LinearMap.zero_apply] using LinearMap.congr_fun (hout p) b

/-- The single common pair (x*,y*) used by the final third arm adds the
same scalar test to every marked or unmarked column. -/
def extraThirdEval {I D : Type*} (xStar : A) (yStar : B) :
    BlockColumns A B I D →ₗ[ℂ] (I⊕D→ℂ) where
  toFun F j := F j xStar yStar
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Requiring zero evaluation by the extra arm is exactly adding a
single common scalar pair to every column's annihilator constraints. -/
theorem add_extra_pair_iff {I D : Type*} [Fintype I] {x : I→A} {y : I→B}
    {a : A} {b : B} {F : BlockColumns A B I D} :
    (∀ j, F j∈(pairEval x y).ker) ∧ extraThirdEval a b F=0 ↔
      ∀ j, F j∈(pairEval (Sum.elim x (fun _ : Unit => a))
        (Sum.elim y (fun _ : Unit => b))).ker := by
  constructor
  · rintro ⟨h,he⟩ j
    apply LinearMap.mem_ker.mpr
    funext i
    cases i with
    | inl i => exact congrFun (LinearMap.mem_ker.mp (h j)) i
    | inr i => exact congrFun he j
  · intro h
    refine ⟨?_,?_⟩
    · intro j
      apply LinearMap.mem_ker.mpr
      funext i
      exact congrFun (LinearMap.mem_ker.mp (h j)) (.inl i)
    · funext j
      exact congrFun (LinearMap.mem_ker.mp (h j)) (.inr ())

#print axioms literalBlockAnn_iff_columns
#print axioms add_extra_pair_iff
end RectangularH3.OddBoundary141
