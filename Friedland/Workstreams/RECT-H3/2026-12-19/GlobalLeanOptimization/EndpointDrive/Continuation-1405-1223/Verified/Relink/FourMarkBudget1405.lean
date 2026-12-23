import FourWholeWidthBudget1405
import Mathlib.Data.Finset.Max
namespace RectangularH3.Four.V24
open scoped BigOperators

def ordinaryIdx1405 {D:ℕ} (h:Fin 2) : Fin (D+2) := ⟨h.val,by have:=h.isLt;omega⟩
def markedIdx1405 {D:ℕ} (j:Fin D) : Fin (D+2) := ⟨j.val+2,by have:=j.isLt;omega⟩

theorem ordinary_marked_sum1405 {D:ℕ} (W:Fin (D+2)→ℕ) :
    (∑j,W j)=W (ordinaryIdx1405 0)+W (ordinaryIdx1405 1)+∑j,W (markedIdx1405 j) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change W (ordinaryIdx1405 0)+(W (ordinaryIdx1405 1)+∑j,W (markedIdx1405 j))=
    W (ordinaryIdx1405 0)+W (ordinaryIdx1405 1)+∑j,W (markedIdx1405 j)
  exact (Nat.add_assoc _ _ _).symm

/-- Choose the maximum-width marked interval first, leaving the original
two ordinary intervals in place. Their widths both fit the same initial
e rows by the paper's true budget b≥k+D−1. -/
theorem paper_mark_budget1405 {b k D:ℕ} (hD:0<D) (W:Fin (D+2)→ℕ)
    (hb:k+D-1≤b)
    (hTotal:(∑j,W j)=k ∨ ((∑j,W j)≤k+D+1 ∧ 2≤W (ordinaryIdx1405 0) ∧ 2≤W (ordinaryIdx1405 1))) :
    ∃ (ρ:Equiv.Perm (Fin D)) (e:ℕ),
      let Wₘ:=fun j=>W (markedIdx1405 (ρ j))
      e+(∑j,Wₘ j)=b ∧
      (∀h:Fin 2,W (ordinaryIdx1405 h)≤e) ∧
      (∀j,Wₘ j≤Wₘ ⟨0,hD⟩) := by
  classical
  let Wₘ₀:Fin D→ℕ:=fun j=>W (markedIdx1405 j)
  obtain ⟨j,_,hmax⟩:=Finset.exists_max_image Finset.univ Wₘ₀
    ⟨⟨0,hD⟩,Finset.mem_univ _⟩
  let ρ:Equiv.Perm (Fin D):=Equiv.swap ⟨0,hD⟩ j
  let Wₘ:Fin D→ℕ:=fun j=>W (markedIdx1405 (ρ j))
  have hsum:(∑j,Wₘ j)=∑j,Wₘ₀ j:=Equiv.sum_comp ρ Wₘ₀
  have htot:=ordinary_marked_sum1405 W
  change (∑ j,W j)=W (ordinaryIdx1405 0)+W (ordinaryIdx1405 1)+(∑j,Wₘ₀ j) at htot
  rw [←hsum] at htot
  let e:=b-(∑j,Wₘ j)
  have hbound : (∑j,Wₘ j)≤b ∧ W (ordinaryIdx1405 0)≤e ∧ W (ordinaryIdx1405 1)≤e := by
    unfold e
    rcases hTotal with h|⟨h,h0,h1⟩ <;> omega
  refine ⟨ρ,e,?_,?_,?_⟩
  · exact Nat.sub_add_cancel hbound.1
  · intro h
    fin_cases h
    · exact hbound.2.1
    · exact hbound.2.2
  · intro h
    change Wₘ₀ (ρ h)≤Wₘ₀ (ρ ⟨0,hD⟩)
    have hr : ρ ⟨0,hD⟩=j := by unfold ρ;exact Equiv.swap_apply_left _ _
    rw [hr]
    exact hmax (ρ h) (Finset.mem_univ _)

#print axioms paper_mark_budget1405
end RectangularH3.Four.V24
