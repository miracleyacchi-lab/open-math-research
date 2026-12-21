import BandD8WindowMatrix1104
import BandCarryAllIntroduced1104

namespace RectangularH3.LowDeficit.BAND

open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private abbrev F := ZMod 1009
private abbrev d8 := case3aD8Input1104

/-- The remaining D8 inputs are finite kernel-recovery checks for the actual
pair, 375 front blocks, and 62 physical windows. This theorem does not
assert that the generated finite-field receipts have passed Lean. -/
theorem case3aD8_grid_of_exact_physical_receipts1104
    (N : Matrix (Fin 13 × Fin 38) (Fin 57) F)
    (fresh : Fin 375 → Matrix (Fin 57) (Fin 8) F)
    (dim : ℕ → ℕ)
    (B : (j : ℕ) → Matrix
      (windowVars (c:=375) (f:=8) case3aD8Cap1104 dim j) (Fin (dim (j+1))) F)
    (hPair : ∀ u : Fin 13 × Fin 38 → F,
      (pairMatrix d8.coordX d8.coordY).mulVec u = 0 → ∃ v, N.mulVec v = u)
    (hFresh : ∀ (i : Fin 375) (v : Fin 57 → F),
      (case3aD8C1104 N (Fin.castLE (by decide : 375≤437) i)).mulVec v = 0 →
        ∃ ξ, (fresh i).mulVec ξ = v)
    (hKernel : ∀ j < 62, ∀ x : windowVars (c:=375) (f:=8) case3aD8Cap1104 dim j → F,
      case3aD8Test1104 N j
        (bandPreRead1104 case3aD8Cap1104 dim j fresh
          (bandAllRead1104 case3aD8Cap1104 dim fresh B j) x) = 0 →
      ∃ z, (B j).mulVec z = x)
    (hZero : dim 62 = 0) : GridSpan 13 38 375 437 := by
  classical
  apply grid_of_mod_literal_zero_conormal d8.coordX d8.coordY d8.coordZ
  let M := (tangentMatrix d8.coordX d8.coordY d8.coordZ)ᵀ
  change Function.Injective M.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro u hu
  change M.mulVec u = 0 at hu
  have h := hu
  have read (s : Fin 375) : ∃ v, N.mulVec v = fun q => u (q.1,q.2,s) :=
    hPair _ (actual_pair_equations d8.coordX d8.coordY d8.coordZ u h s)
  let v (s : Fin 375) := Classical.choose (read s)
  have hv (s : Fin 375) : N.mulVec (v s) = fun q => u (q.1,q.2,s) :=
    Classical.choose_spec (read s)
  have hvFresh (i : Fin 375) : ∃ ξ, (fresh i).mulVec ξ = v i := by
    apply hFresh
    rw [case3aD8C1104, ← Matrix.mulVec_mulVec, hv i]
    have hs := initial_literal_slice_equations d8 (by decide : 375≤437) u h i
    funext p
    rw [case3aD8Retained_apply1104, Pi.zero_apply]
    split
    · exact hs.1 _
    · exact hs.2 _
  have hvZero : v = 0 :=
    bandAllRead_terminal1104 case3aD8Cap1104 dim fresh B (case3aD8Test1104 N) v 62
      case3aD8Cap_ends1104.1 case3aD8Cap_ends1104.2 hZero hvFresh
      (fun j hj => case3aD8Test_of_conormal1104 N u h v hv j hj)
      (fun j _ r s hs => case3aD8Test_support1104 N j r s hs) hKernel
  rw [Submodule.mem_bot]
  funext p
  obtain ⟨a,b,c⟩ := p
  have hz := hv c
  rw [hvZero, Pi.zero_apply, Matrix.mulVec_zero] at hz
  exact (congrFun hz (a,b)).symm

#print axioms case3aD8_grid_of_exact_physical_receipts1104
end RectangularH3.LowDeficit.BAND
