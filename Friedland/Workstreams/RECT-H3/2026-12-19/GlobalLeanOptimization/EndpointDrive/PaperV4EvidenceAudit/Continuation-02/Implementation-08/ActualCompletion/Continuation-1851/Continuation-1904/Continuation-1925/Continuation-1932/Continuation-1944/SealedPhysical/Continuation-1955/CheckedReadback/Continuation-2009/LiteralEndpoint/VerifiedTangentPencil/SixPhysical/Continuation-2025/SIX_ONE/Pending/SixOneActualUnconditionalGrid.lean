import SixOneActualD1EtaDataExists
import SixOneActualViaEta
namespace RectangularH3.FirstAxes.SixOne
noncomputable section

theorem actualD1_grid_unconditional {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U = 6 ∨ U = 7) :
    GridSpan 6 (3*k+s) (2*(3*k+s)+U-1) (4*(3*k+s)-1) := by
  classical
  obtain ⟨d⟩ := actualD1_eta_data_exists hk hs hU
  exact actualSixOne_grid_of_zero_eta
    (a:=6) (b:=3*k+s) (c:=2*(3*k+s)+U-1) (r:=4*(3*k+s)-1)
    (L:=fun g => Fin (d1ActualM k s g)) (K:=D1K k s)
    (D:=ActualD1Label k s) (T:=D1T k s U) (J:=ActualD1Neighbor k s)
    (actualD1CountEquiv hk hs) d.Q d.Y d.z id (actualD1Neighbor k s) (fun _ _ => rfl)
    d.base d.shift d.vel d.same (fun g => g+1) (fun g => g+2)
    (fun j => (by decide : ∀ g : Fin 6, g+1≠g+2) j.1)
    d.hQ d.hPivot d.w d.h₁ d.h₂ d.frame d.hc d.hd d.hzero
end
end RectangularH3.FirstAxes.SixOne
