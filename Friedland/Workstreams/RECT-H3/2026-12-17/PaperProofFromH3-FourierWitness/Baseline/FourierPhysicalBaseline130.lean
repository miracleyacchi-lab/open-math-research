import FourierKernelRoster130
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! MF6: take actual kernel vectors times the physical second coordinate
basis, and copy them independently in the genuine code coordinates. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open Module Submodule
noncomputable section

variable {I J V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {n : ℕ}

def columnwise (π : J → V →ₗ[ℂ] W) :
    (I → J → V) →ₗ[ℂ] (I → J → W) where
  toFun x i j := π j (x i j)
  map_add' x y := by
    funext i j
    exact map_add (π j) (x i j) (y i j)
  map_smul' d x := by
    funext i j
    exact map_smul (π j) d (x i j)

@[simp] theorem columnwise_apply (π : J → V →ₗ[ℂ] W)
    (x : I → J → V) (i : I) (j : J) : columnwise π x i j = π j (x i j) := rfl

/-- The pure coordinate array is a literal rank-one product, not an
abstract lift chosen independently after taking the quotient. -/
def rawCodedProduct (z : I → ℂ) (x : V) (y : J → ℂ) : I → J → V :=
  fun i j => (z i * y j) • x

theorem project_coded_product (π : J → V →ₗ[ℂ] W)
    (z : I → ℂ) (x : V) (y : J → ℂ) (i : I) (j : J) :
    columnwise π (rawCodedProduct z x y) i j = (z i*y j) • π j x := by
  exact map_smul (π j) _ _

abbrev ColumnRadialIndex (J : Type*) (n : ℕ) := Σ _j : J, Fin n
abbrev CodedBaselineIndex (I J : Type*) (n : ℕ) := Σ _i : I, ColumnRadialIndex J n

variable [DecidableEq I] [DecidableEq J]

def columnRadial (v : J → Fin n → V) (r : ColumnRadialIndex J n) : J → V :=
  Pi.single r.1 (v r.1 r.2)

def codedBaseline (v : J → Fin n → V) (r : CodedBaselineIndex I J n) : I → J → V :=
  Pi.single r.1 (columnRadial v r.2)

/-- Each baseline column really is the code singleton times the named
first mark times the physical second singleton. -/
theorem codedBaseline_actual (v : J → Fin n → V) (r : CodedBaselineIndex I J n) :
    codedBaseline v r =
      rawCodedProduct (Pi.single r.1 (1:ℂ)) (v r.2.1 r.2.2) (Pi.single r.2.1 (1:ℂ)) := by
  funext i j
  by_cases hi : i = r.1
  · subst i
    by_cases hj : j = r.2.1
    · subst j
      simp [codedBaseline,columnRadial,rawCodedProduct]
    · simp [codedBaseline,columnRadial,rawCodedProduct,Pi.single_eq_of_ne hj]
  · simp [codedBaseline,rawCodedProduct,Pi.single_eq_of_ne hi]

theorem independent_column_radials (v : J → Fin n → V)
    (hv : ∀ j, LinearIndependent ℂ (v j)) :
    LinearIndependent ℂ (columnRadial v) :=
  Pi.linearIndependent_single v hv

theorem independent_coded_baseline (v : J → Fin n → V)
    (hv : ∀ j, LinearIndependent ℂ (v j)) :
    LinearIndependent ℂ (codedBaseline (I := I) v) :=
  Pi.linearIndependent_single (fun _ : I => columnRadial v)
    (fun _ => independent_column_radials v hv)

theorem coded_baseline_in_kernel (π : J → V →ₗ[ℂ] W) (v : J → Fin n → V)
    (hz : ∀ j l, π j (v j l) = 0) (r : CodedBaselineIndex I J n) :
    columnwise π (codedBaseline v r) = 0 := by
  funext i j
  rw [codedBaseline_actual,project_coded_product]
  by_cases hj : j = r.2.1
  · subst j
    simp [hz]
  · simp [Pi.single_eq_of_ne hj]

/-- The exact baseline after extending independent owners to a kernel
basis in every column. -/
def baselineOfBases {π : J → V →ₗ[ℂ] W}
    (B : ∀ j, Basis (Fin n) ℂ (LinearMap.ker (π j))) :
    CodedBaselineIndex I J n → I → J → V :=
  codedBaseline (fun j l => B j l)

theorem baselineOfBases_independent {π : J → V →ₗ[ℂ] W}
    (B : ∀ j, Basis (Fin n) ℂ (LinearMap.ker (π j))) :
    LinearIndependent ℂ (baselineOfBases (I := I) B) := by
  exact independent_coded_baseline _ (fun j =>
    (B j).linearIndependent.map' (LinearMap.ker (π j)).subtype (ker_subtype _))

theorem baselineOfBases_in_kernel {π : J → V →ₗ[ℂ] W}
    (B : ∀ j, Basis (Fin n) ℂ (LinearMap.ker (π j))) (r : CodedBaselineIndex I J n) :
    columnwise π (baselineOfBases B r) = 0 :=
  coded_baseline_in_kernel π _ (fun j l => LinearMap.mem_ker.mp (B j l).property) r

/-- No fake virtual marks are in the baseline: its span is the full
actual kernel of the common columnwise map. -/
theorem baselineOfBases_span [Fintype I] [Fintype J] {π : J → V →ₗ[ℂ] W}
    (B : ∀ j, Basis (Fin n) ℂ (LinearMap.ker (π j))) :
    span ℂ (Set.range (baselineOfBases (I := I) B)) = LinearMap.ker (columnwise π) := by
  classical
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨r,rfl⟩
    exact LinearMap.mem_ker.mpr (baselineOfBases_in_kernel B r)
  · intro x hx
    let k (i : I) (j : J) : LinearMap.ker (π j) :=
      ⟨x i j, LinearMap.mem_ker.mpr (congrFun (congrFun (LinearMap.mem_ker.mp hx) i) j)⟩
    let d (r : CodedBaselineIndex I J n) : ℂ :=
      (B r.2.1).repr (k r.1 r.2.1) r.2.2
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨d,?_⟩
    funext i j
    simp only [Fintype.sum_sigma,Finset.sum_apply,Pi.smul_apply,
      baselineOfBases,codedBaseline,columnRadial]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      rw [Finset.sum_eq_single j]
      · simp only [Pi.single_eq_same]
        simpa only [d,map_sum,map_smul,Submodule.subtype_apply] using
          congrArg (LinearMap.ker (π j)).subtype ((B j).sum_repr (k i j))
      · intro j' _ hj'
        apply Finset.sum_eq_zero
        intro l _
        simp [Pi.single_eq_of_ne hj'.symm]
      · simp
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro j' _
      apply Finset.sum_eq_zero
      intro l _
      simp [Pi.single_eq_of_ne hi'.symm]
    · simp

/-- This is the actual owner coordinate used later for its b−1 off-own
directions. No renaming of a chosen first vector is allowed. -/
theorem baseline_actual_owner {π : J → V →ₗ[ℂ] W} {Owner : J → Type*}
    (owner : ∀ j, Owner j → V) (roster : ∀ j, KernelRoster (π j) n (owner j))
    (i : I) (j : J) (ω : Owner j) :
    baselineOfBases (fun j => (roster j).basis) ⟨i,j,(roster j).slot ω⟩ =
      rawCodedProduct (Pi.single i (1:ℂ)) (owner j ω) (Pi.single j (1:ℂ)) := by
  unfold baselineOfBases
  rw [codedBaseline_actual]
  change rawCodedProduct (Pi.single i (1:ℂ))
    ((roster j).basis ((roster j).slot ω) : V) (Pi.single j (1:ℂ)) = _
  rw [(roster j).owner_eq ω]

#print axioms independent_coded_baseline
#print axioms baselineOfBases_independent
#print axioms baselineOfBases_span
#print axioms baseline_actual_owner
end
end RectangularH3.FortyEight.Fourier.Main
