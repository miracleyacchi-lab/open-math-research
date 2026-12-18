import SmallWideCoreIndexJets156

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial Filter
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
universe u
variable {I O : Type u} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

def coreGraphNumer156 (B : Matrix (O) (I) P153) (L : Matrix (I) (O) ℂ) :
    Matrix (O) (I) P153 :=
  (1 - atZero153 B * L).map Polynomial.C * B *
    (L.map Polynomial.C * B).adjugate

def coreGraphDenom156 (B : Matrix (O) (I) P153) (L : Matrix (I) (O) ℂ) : P153 :=
  (L.map Polynomial.C * B).det

theorem core_graph_chart_derivative156 (B : Matrix (O) (I) P153)
    (L : Matrix (I) (O) ℂ) (hL : L * atZero153 B = 1) (i : O) (j : I) :
    HasDerivAt (fun t : ℂ => (coreGraphNumer156 B L i j).eval t / (coreGraphDenom156 B L).eval t)
      (((1 - atZero153 B * L) * jet153 B : Matrix (O) (I) ℂ) i j) 0 := by
  let P := 1 - atZero153 B * L
  let A := L.map Polynomial.C * B
  have hconst {a b : Type u} (U : Matrix a b ℂ) : atZero153 (U.map Polynomial.C) = U := by
    ext a b
    simp [atZero153]
  have heval {a b c : Type u} [Fintype b] (U : Matrix a b P153) (V : Matrix b c P153) :
      atZero153 (U*V) = atZero153 U * atZero153 V := by rw [atZero153, Matrix.map_mul]; rfl
  have hA : atZero153 A = 1 := by
    change atZero153 (L.map Polynomial.C * B) = 1
    rw [heval (L.map Polynomial.C) B, hconst L, hL]
  have hd : (coreGraphDenom156 B L).eval 0 = 1 := by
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
  have hN : atZero153 (coreGraphNumer156 B L) = 0 := by
    change atZero153 ((P.map Polynomial.C * B) * A.adjugate) = 0
    rw [heval (P.map Polynomial.C * B) A.adjugate,hp,Matrix.zero_mul]
  have hjet : jet153 (coreGraphNumer156 B L) = P * jet153 B := by
    have hJ : jet153 (P.map Polynomial.C) = 0 := by
      ext a b
      simp [jet153]
    change jet153 ((P.map Polynomial.C * B) * A.adjugate) = P * jet153 B
    rw [jet_mul153,ha,Matrix.mul_one,hp,Matrix.zero_mul,add_zero,jet_mul153,hJ,hconst P,Matrix.zero_mul,zero_add]
  have hn : (coreGraphNumer156 B L i j).eval 0 = 0 := congrFun (congrFun hN i) j
  have hh := ((coreGraphNumer156 B L i j).hasDerivAt 0).fun_div
    ((coreGraphDenom156 B L).hasDerivAt 0) (by rw [hd]; exact one_ne_zero)
  simpa [P,hd,hn,show (coreGraphNumer156 B L i j).derivative.eval 0 = (P * jet153 B) i j from
    congrFun (congrFun hjet i) j] using hh

theorem core_graph_model156 (F B : Matrix (O) (I) ℂ)
    (L : Matrix (I) (O) ℂ) (hL : L * F = 1)
    (hdet : (L*B).det ≠ 0) :
    ∃ U : Matrix (O) (I) ℂ,
      L*U = 1 ∧ U*(L*B) = B ∧ L*((1-F*L)*U) = 0 ∧
      U = F + (L*B).det⁻¹ • ((1-F*L)*B*(L*B).adjugate) := by
  let A := L*B
  let U := A.det⁻¹ • (B*A.adjugate)
  have h1 : L * U = 1 := by
    change L * (A.det⁻¹ • (B*A.adjugate)) = 1
    rw [Matrix.mul_smul,← Matrix.mul_assoc,show L*B = A from rfl,
      Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hdet,one_smul]
  have h2 : U * A = B := by
    change (A.det⁻¹ • (B*A.adjugate)) * A = B
    rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_smul,inv_mul_cancel₀ hdet,one_smul]
  have hG : U = F + (1-F*L)*U := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h1,Matrix.mul_one]
    abel
  refine ⟨U,h1,h2,?_,?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hL, Matrix.one_mul, sub_self, Matrix.zero_mul]
  ·
    calc
      U = F + (1-F*L)*U := hG
      _ = _ := by
        change F + (1-F*L) * (A.det⁻¹ • (B*A.adjugate)) = _
        rw [Matrix.mul_smul,← Matrix.mul_assoc]


#print axioms core_graph_chart_derivative156
#print axioms core_graph_model156
end
end RectangularH3.FortyEight.SmallWide
