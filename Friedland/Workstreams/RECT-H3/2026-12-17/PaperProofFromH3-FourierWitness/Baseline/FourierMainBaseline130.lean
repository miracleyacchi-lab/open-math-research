import FourierPhysicalBaseline130

/-! Put all column rosters in one baseline, without moving or replacing
any owner. A single first-coordinate chart applies to all columns. -/
namespace RectangularH3.FortyEight.Fourier.Main
open Module
noncomputable section

variable {O Tail : Type*} [Fintype O] [AddCommGroup Tail] [Module ℂ Tail]
  [FiniteDimensional ℂ Tail]

/-- One common first-coordinate chart, not a distinct change of first
coordinates for each physical column. -/
def mainCoordinates (a : ℕ) (ha : 5+2*Fintype.card O+finrank ℂ Tail = a) :
    MainSpace O Tail ≃ₗ[ℂ] (Fin a → ℂ) :=
  (Module.finBasisOfFinrankEq ℂ _ (mainSpace_dim.trans ha)).equivFun

theorem coded_baseline_count (e b n : ℕ) :
    Fintype.card (CodedBaselineIndex (Fin e) (Fin b) n) = e*b*n := by
  simp [CodedBaselineIndex,ColumnRadialIndex,Fintype.card_sigma,mul_assoc]

/-- Exact simultaneous first-mark rosters and actual baseline columns.
Owner selection is supplied once; the extension operates within each
true column kernel and preserves each supplied mark literally. -/
theorem physical_main_baseline {a q e b : ℕ}
    (ha : 5+2*Fintype.card O+finrank ℂ Tail = a) (hq : Fintype.card O+1 = q)
    (lam η u : Fin b → ℂ) (μ : Fin b → O → ℂ)
    (hlam : ∀ j, lam j ≠ 0) (hu : ∀ j, u j ≠ 0)
    {Owner : Fin b → Type*} (owner : ∀ j, Owner j → MainSpace O Tail)
    (howner : ∀ j, LinearIndependent ℂ (owner j))
    (hzero : ∀ j i, assembledColumn (lam j) (η j) (u j) (μ j) (owner j i) = 0) :
    let π := fun j => assembledColumn (Tail := Tail) (lam j) (η j) (u j) (μ j)
    ∃ B : ∀ j, KernelRoster (π j) (a-q-1) (owner j),
      LinearIndependent ℂ (baselineOfBases (I := Fin e) (fun j => (B j).basis)) ∧
      Submodule.span ℂ (Set.range (baselineOfBases (I := Fin e) (fun j => (B j).basis))) =
        LinearMap.ker (columnwise π) ∧
      ∀ (i : Fin e) j ω,
        baselineOfBases (fun j => (B j).basis) ⟨i,j,(B j).slot ω⟩ =
          rawCodedProduct (Pi.single i (1:ℂ)) (owner j ω) (Pi.single j (1:ℂ)) := by
  dsimp only
  let B j := Classical.choice
    (assembled_kernel_roster (lam j) (η j) (u j) (μ j) (hlam j) (hu j)
      ha hq (owner j) (howner j) (hzero j))
  exact ⟨B, baselineOfBases_independent (fun j => (B j).basis),
    baselineOfBases_span (fun j => (B j).basis), baseline_actual_owner owner B⟩

#print axioms coded_baseline_count
#print axioms physical_main_baseline
end
end RectangularH3.FortyEight.Fourier.Main
