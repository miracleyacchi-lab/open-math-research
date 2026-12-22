import Mathlib.Data.Complex.Basic
import SixOneActualOddResidueRoster
import SixOneActualReceiverBudget
import SixOneD1CommonMinor
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
noncomputable section

theorem actualD1A_common_Cauchy_witness {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7) (i : Fin 3)
    (u w : Fin (d1ActualPA k s i) → ℂ)
    (hu : Injective u) (hw : ∀ j, w j ≠ 0) :
    let p := d1ActualPA k s i
    let K := d1ActualK k s (d1ActualA i)
    let ell := d1ActualThirdWidth U (d1ActualA i)
    ∃ (axis : (g : Fin ell) → (d1Group p ell g ⊕ d1Group p ell g) ↪ Fin K)
      (Y : Fin p → Fin K → ℂ) (speed : Fin p → ℂ),
      ∀ g, (d1ClusterMinor (fun j : d1Group p ell g => j.val)
        (fun i h => w h / (u h - u i.val)) speed
        (fun h j => Y h (axis g j))).det ≠ 0 := by
  classical
  dsimp only
  have hK : d1ActualK k s (d1ActualA i) = d1EvenK k s i+1 := by
    fin_cases i <;> rfl
  have hEll : d1ActualThirdWidth U (d1ActualA i) = U := by
    fin_cases i <;> exact Nat.sub_zero U
  rw [hK,hEll]
  have h := d1OddRoster_actual hk hs hU i
  dsimp only at h
  let p := d1ActualPA k s i
  let K := d1EvenK k s i+1
  let I (g : Fin U) := d1Group p U g
  have hU' : 6 ≤ U := by omega
  have he (g : Fin U) := actualD1OddResidueRoster g hk
    (show 2 ≤ p from h.2.1) (show p ≤ 2*k+2 from h.2.2.1)
    (show k ≤ K from h.1) hU'
  choose outside labels axes hlabels ho using he
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨x,_,hx⟩ := d1_common_cluster_minors labels axes u w hu
    (fun _ _ => hw _) 1 one_ne_zero
  refine ⟨axes,fun l a => x (Sum.inl (l,a)),fun l => x (Sum.inr l),?_⟩
  intro g
  have hdet := hx g
  rw [d1ClusterPolynomial,d1ClusterMinor_map] at hdet
  simpa only [eval_C,eval_X,hlabels] using hdet
end
end RectangularH3.FirstAxes.SixOne
