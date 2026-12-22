import SixOneActualD1EtaDataThinExists
import SixOneActualD1GridFromEtaData
namespace RectangularH3.FirstAxes.SixOne
theorem actualD1_grid_unconditional {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U = 6 ∨ U = 7) :
    GridSpan 6 (3*k+s) (2*(3*k+s)+U-1) (4*(3*k+s)-1) :=
  (actualD1_eta_data_thin_exists hk hs hU).elim (actualD1_grid_from_eta_data hk hs)
end RectangularH3.FirstAxes.SixOne
