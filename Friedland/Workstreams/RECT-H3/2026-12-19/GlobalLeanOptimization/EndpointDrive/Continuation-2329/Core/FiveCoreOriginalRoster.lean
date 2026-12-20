import FiveCoreArbitraryBlocks
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.FiveCorePoles
open scoped BigOperators

inductive OriginalBlockType
  | A | BPrime | C
  deriving DecidableEq

def OriginalBlockType.width : OriginalBlockType → ℕ
  | .A => 1
  | .BPrime => 2
  | .C => 1

def OriginalBlockType.quotient : OriginalBlockType → ℕ
  | .A => 2
  | .BPrime => 5
  | .C => 3

def OriginalBlockType.radials : OriginalBlockType → ℕ
  | .A => 4
  | .BPrime => 7
  | .C => 3

def OriginalBlockType.split : (g : OriginalBlockType) →
    Fin g.radials ⊕ Fin g.quotient ≃ Fin 6 × Fin g.width
  | .A => (@finSumFinEquiv 4 2).trans (@finProdFinEquiv 6 1).symm
  | .BPrime => (@finSumFinEquiv 7 5).trans (@finProdFinEquiv 6 2).symm
  | .C => (@finSumFinEquiv 3 3).trans (@finProdFinEquiv 6 1).symm

abbrev OriginalRoster (A B C : ℕ) := Fin A ⊕ (Fin B ⊕ Fin C)

def originalRosterType {A B C : ℕ} : OriginalRoster A B C → OriginalBlockType
  | .inl _ => .A
  | .inr (.inl _) => .BPrime
  | .inr (.inr _) => .C

theorem originalRoster_cards {A B C : ℕ} :
    Fintype.card (Σ g : OriginalRoster A B C, Fin (originalRosterType g).width) = A+2*B+C ∧
    Fintype.card (Σ g : OriginalRoster A B C, Fin (originalRosterType g).quotient) = 2*A+5*B+3*C ∧
    Fintype.card (Σ g : OriginalRoster A B C, Fin (originalRosterType g).radials) = 4*A+7*B+3*C := by
  have hc (m k : ℕ) : (∑ _ : Fin m, k) = m*k := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
  refine ⟨?_,?_,?_⟩
  · rw [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ _ : Fin A, (1 : ℕ)) + ((∑ _ : Fin B, (2 : ℕ)) + (∑ _ : Fin C, (1 : ℕ))) = _
    simp only [hc]
    omega
  · rw [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ _ : Fin A, (2 : ℕ)) + ((∑ _ : Fin B, (5 : ℕ)) + (∑ _ : Fin C, (3 : ℕ))) = _
    simp only [hc]
    omega
  · rw [Fintype.card_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ _ : Fin A, (4 : ℕ)) + ((∑ _ : Fin B, (7 : ℕ)) + (∑ _ : Fin C, (3 : ℕ))) = _
    simp only [hc]
    omega

/-- Exact sizes for the original six-row core: one A/B′ or B′/C roster,
no change of width, quotient or number of original rank-one products. -/
theorem original_roster_exists {b H : ℕ} (hb : 2*b ≤ H) (ht : H ≤ 3*b) :
    ∃ A B C,
      (A=0 ∨ C=0) ∧
      Nonempty (Fin b ≃ Σ g : OriginalRoster A B C, Fin (originalRosterType g).width) ∧
      Nonempty (Fin H ≃ Σ g : OriginalRoster A B C, Fin (originalRosterType g).quotient) ∧
      Nonempty (Fin (6*b-H) ≃ Σ g : OriginalRoster A B C, Fin (originalRosterType g).radials) := by
  obtain ⟨A,B,C,hb',hH,ha⟩ := fivecore_block_counts hb ht
  obtain ⟨hw,hq,hr⟩ := originalRoster_cards (A:=A) (B:=B) (C:=C)
  refine ⟨A,B,C,ha,?_,?_,?_⟩
  · exact ⟨(Fintype.equivFinOfCardEq (hw.trans hb')).symm⟩
  · exact ⟨(Fintype.equivFinOfCardEq (hq.trans hH)).symm⟩
  · exact ⟨(Fintype.equivFinOfCardEq (hr.trans (by omega))).symm⟩

#print axioms original_roster_exists
end RectangularH3.FiveCorePoles
