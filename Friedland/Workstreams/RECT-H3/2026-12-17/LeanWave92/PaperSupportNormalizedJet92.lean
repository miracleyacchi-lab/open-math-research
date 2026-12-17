import PaperSupportRational86

/-! A normalized graph can start at a nonzero graph. Its genuine support
derivative uses the ordinary quotient rule, and determines the projected
derivatives of every physical label, not just the pivot labels. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K I J P : Type} [Field K] [Fintype P]

theorem support_normalized_jet92
    (d : K[X]) (N : Matrix I P K[X]) (A : Matrix P J K[X])
    (B : Matrix I J K[X]) (G : Matrix I P K)
    (hgraph : d • B = N * A)
    (hN : jet0Mat83 N = d.eval 0 • G) (hB : jet0Mat83 B = G * jet0Mat83 A)
    (hd : d.eval 0 ≠ 0) :
    jet1Mat83 B - G * jet1Mat83 A =
      ((d.eval 0)⁻¹ • (jet1Mat83 N - d.derivative.eval 0 • G)) * jet0Mat83 A := by
  have h := congrArg jet1Mat83 hgraph
  rw [jet1_smul83,jet1_mul83,hB,hN,Matrix.smul_mul] at h
  have hscaled :
      d.eval 0 • (jet1Mat83 B - G * jet1Mat83 A) =
        (jet1Mat83 N - d.derivative.eval 0 • G) * jet0Mat83 A := by
    rw [smul_sub,Matrix.sub_mul,Matrix.smul_mul]
    have hh := congrArg (fun x : Matrix I J K =>
      x - d.derivative.eval 0 • (G * jet0Mat83 A) - d.eval 0 • (G * jet1Mat83 A)) h
    calc
      _ = d.derivative.eval 0 • (G * jet0Mat83 A) + d.eval 0 • jet1Mat83 B -
          d.derivative.eval 0 • (G * jet0Mat83 A) - d.eval 0 • (G * jet1Mat83 A) := by abel
      _ = jet1Mat83 N * jet0Mat83 A + d.eval 0 • (G * jet1Mat83 A) -
          d.derivative.eval 0 • (G * jet0Mat83 A) - d.eval 0 • (G * jet1Mat83 A) := hh
      _ = _ := by abel
  calc
    _ = (d.eval 0)⁻¹ • (d.eval 0 • (jet1Mat83 B - G * jet1Mat83 A)) := by
      rw [smul_smul,inv_mul_cancel₀ hd,one_smul]
    _ = _ := by rw [hscaled,Matrix.smul_mul]

#print axioms support_normalized_jet92
end RectangularH3.Paper
