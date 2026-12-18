import SmallWideCoreChartJets153
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial
noncomputable section
variable {s w : ℕ}

/-- Coordinates of the graph of a marked row, using a fixed left
inverse at the seed. The numerator is polynomial. -/
def coreGraphNumer154 (B : Matrix (Fin w) (Fin s) P153) (L : Matrix (Fin s) (Fin w) ℂ) :
    Matrix (Fin w) (Fin s) P153 :=
  (1 - atZero153 B * L).map Polynomial.C * B *
    (L.map Polynomial.C * B).adjugate

def coreGraphDenom154 (B : Matrix (Fin w) (Fin s) P153) (L : Matrix (Fin s) (Fin w) ℂ) : P153 :=
  (L.map Polynomial.C * B).det

theorem core_graph_chart_derivative154 (B : Matrix (Fin w) (Fin s) P153)
    (L : Matrix (Fin s) (Fin w) ℂ) (hL : L * atZero153 B = 1) (i : Fin w) (j : Fin s) :
    HasDerivAt (fun t : ℂ => (coreGraphNumer154 B L i j).eval t / (coreGraphDenom154 B L).eval t)
      (((1 - atZero153 B * L) * jet153 B : Matrix (Fin w) (Fin s) ℂ) i j) 0 := by
  let P := 1 - atZero153 B * L
  let A := L.map Polynomial.C * B
  have hconst {a b : Type} (U : Matrix a b ℂ) : atZero153 (U.map Polynomial.C) = U := by
    ext a b
    simp [atZero153]
  have heval {a b c : Type} [Fintype b] (U : Matrix a b P153) (V : Matrix b c P153) :
      atZero153 (U*V) = atZero153 U * atZero153 V := by rw [atZero153, Matrix.map_mul]; rfl
  have hA : atZero153 A = 1 := by
    change atZero153 (L.map Polynomial.C * B) = 1
    rw [heval (L.map Polynomial.C) B, hconst L, hL]
  have hd : (coreGraphDenom154 B L).eval 0 = 1 := by
    change (Polynomial.evalRingHom (0 : ℂ)) A.det = 1
    calc
      _ = (atZero153 A).det := (Polynomial.evalRingHom (0 : ℂ)).map_det A
      _ = 1 := by rw [hA, Matrix.det_one]
  have ha : atZero153 A.adjugate = 1 := by
    change (Polynomial.evalRingHom (0 : ℂ)).mapMatrix A.adjugate = 1
    rw [RingHom.map_adjugate]
    change (atZero153 A).adjugate = 1
    rw [hA, Matrix.adjugate_one]
  have hP : P * atZero153 B = 0 := by
    change (1 - atZero153 B * L) * atZero153 B = 0
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,hL,Matrix.mul_one,sub_self]
  have hp : atZero153 (P.map Polynomial.C * B) = 0 := by rw [heval (P.map Polynomial.C) B,hconst P,hP]
  have hN : atZero153 (coreGraphNumer154 B L) = 0 := by
    change atZero153 ((P.map Polynomial.C * B) * A.adjugate) = 0
    rw [heval (P.map Polynomial.C * B) A.adjugate,hp,Matrix.zero_mul]
  have hjet : jet153 (coreGraphNumer154 B L) = P * jet153 B := by
    have hJ : jet153 (P.map Polynomial.C) = 0 := by
      ext a b
      simp [jet153]
    change jet153 ((P.map Polynomial.C * B) * A.adjugate) = P * jet153 B
    rw [jet_mul153,ha,Matrix.mul_one,hp,Matrix.zero_mul,add_zero,jet_mul153,hJ,hconst P,Matrix.zero_mul,zero_add]
  have hn : (coreGraphNumer154 B L i j).eval 0 = 0 := congrFun (congrFun hN i) j
  have hh := ((coreGraphNumer154 B L i j).hasDerivAt 0).fun_div
    ((coreGraphDenom154 B L).hasDerivAt 0) (by rw [hd]; exact one_ne_zero)
  simpa [P,hd,hn,show (coreGraphNumer154 B L i j).derivative.eval 0 = (P * jet153 B) i j from
    congrFun (congrFun hjet i) j] using hh

#print axioms core_graph_chart_derivative154
end
end RectangularH3.FortyEight.SmallWide
