import SixOneActualReceiverBudget
namespace RectangularH3.FirstAxes.SixOne
theorem d1ActualReceiverSourceBudget {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (g u : Fin 6) :
    let p := d1ActualInCount k s g
    let t := d1ActualK k s g * d1ActualThirdWidth U g
    let N := d1ActualExteriorCount k s g
    let M := d1ActualM k s u
    t ≤ min t (M+p) + (N-M) := by
  dsimp only
  have h := d1ActualReceiverColumnBudget hk hs hU g
  dsimp only at h
  have hsum : d1ActualK k s g * d1ActualThirdWidth U g ≤
      d1ActualExteriorCount k s g + d1ActualInCount k s g := by omega
  have hu : d1ActualM k s u ≤ d1ActualExteriorCount k s g := by
    unfold d1ActualM d1ActualExteriorCount
    split_ifs <;> omega
  omega
end RectangularH3.FirstAxes.SixOne
