import D8TerminalLocalStep1226
import BandD8GridFromPhysicalReceipts1104

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev d8 := case3aD8Input1104
private abbrev cap := case3aD8Cap1104
private abbrev Vars (dim : ℕ → ℕ) (j : ℕ) := windowVars (c := 375) (f := 8) cap dim j

/-- Original physical endpoint with one-sided kernel recovery.  The inherited
band reader preserves all slices already introduced, including retired ones.
Only the 61 pre-terminal windows require externally supplied recovery. -/
theorem grid_13_38_375_of_one_sided_prefix1248
    (fresh : Fin 375 → Matrix U E F) (dim : ℕ → ℕ)
    (B : (j : ℕ) → Matrix (Vars dim j) (Fin (dim (j+1))) F)
    (hPair : ∀ u : Fin 13 × Fin 38 → F,
      (pairMatrix d8.coordX d8.coordY).mulVec u = 0 →
      ∃ v, D8WidePair1139.pairBasis.mulVec v = u)
    (hFresh : ∀ (i : Fin 375) (v : U → F),
      (case3aD8C1104 D8WidePair1139.pairBasis (Fin.castLE (by decide : 375≤437) i)).mulVec v = 0 →
      ∃ ξ, (fresh i).mulVec ξ = v)
    (hPrefix : ∀ j < 61, ∀ x : Vars dim j → F,
      case3aD8Test1104 D8WidePair1139.pairBasis j
        (bandPreRead1104 cap dim j fresh (bandAllRead1104 cap dim fresh B j) x) = 0 →
      ∃ z, (B j).mulVec z = x)
    (h61 : dim 61 = 3) (h62 : dim 62 = 0)
    (hOld : fresh ⟨373,by decide⟩ = fresh373)
    (hNew : fresh ⟨374,by decide⟩ = fresh374)
    (hB : terminalTail dim B h61 = tail60) :
    GridSpan 13 38 375 437 := by
  apply case3aD8_grid_of_exact_physical_receipts1104
    D8WidePair1139.pairBasis fresh dim B hPair hFresh ?_ h62
  intro j hj x hx
  by_cases hp : j < 61
  · exact hPrefix j hp x hx
  · have h : j = 61 := by omega
    subst j
    exact terminal_step_original_pair1226 fresh dim B h61 hOld hNew hB x hx

#print axioms grid_13_38_375_of_one_sided_prefix1248
end RectangularH3.LowDeficit.BAND.D8Terminal
