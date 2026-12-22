import SixOneEvenActualWitness
import SixOneActualReceiverBudget
import Mathlib.Logic.Equiv.Set
namespace RectangularH3.FirstAxes.SixOne
open Matrix Function
open scoped BigOperators
noncomputable section

theorem actualD1B_common_linear_witness {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7) (i : Fin 3)
    (u w : Fin (d1ActualPB k s i) → ℂ)
    (hu : Injective u) (hsum : ∑ j,w j = 0)
    (j₀ : Fin (d1ActualPB k s i)) (hw : w j₀ ≠ 0) :
    let p := d1ActualPB k s i
    let K := d1ActualK k s (d1ActualB i)
    let ell := d1ActualThirdWidth U (d1ActualB i)
    ∃ (axis : Unit ⊕ Unit ↪ Fin K) (_third : Fin p ↪ Fin ell)
      (Y : Fin p → Fin K → ℂ),
      ∀ j : Fin p, (d1ClusterMinor (fun _ : Unit => j)
        (fun _ h => w h / (u h - u j)) u
        (fun h a => Y h (axis a))).det ≠ 0 := by
  classical
  dsimp only
  have hK : d1ActualK k s (d1ActualB i) = d1EvenK k s (i+2) := by
    fin_cases i <;> rfl
  have hEll : d1ActualThirdWidth U (d1ActualB i) = U-1 := by
    fin_cases i <;> rfl
  rw [hK,hEll]
  have hcard : Fintype.card (Unit ⊕ Unit) ≤
      Fintype.card (Fin (d1EvenK k s (i+2))) := by
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    unfold d1EvenK
    split_ifs <;> omega
  obtain ⟨axis⟩ := Embedding.nonempty_of_card_le hcard
  have hb := (d1ActualEvenBudget hk hs hU i).2.2
  have hc : Fintype.card (Fin (d1ActualPB k s i)) ≤ Fintype.card (Fin (U-1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨third⟩ := Embedding.nonempty_of_card_le hc
  obtain ⟨Y,hY⟩ := even_packet_common_literal_minors u w hu hsum j₀
  refine ⟨axis,third,fun j => Function.extend axis (Y j) 0,fun j => ?_⟩
  have hd : (fun h a => Function.extend axis (Y h) 0 (axis a)) = Y := by
    funext h a
    exact axis.injective.extend_apply (Y h) 0 a
  rw [hd,hY j]
  exact hw
end
end RectangularH3.FirstAxes.SixOne
