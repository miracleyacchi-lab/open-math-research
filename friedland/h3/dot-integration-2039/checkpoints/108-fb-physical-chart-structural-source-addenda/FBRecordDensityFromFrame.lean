import FBRationalCurveDensityV4
import FBRationalFrameCurveV3
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Connect the exact frame numerator identity to the already accepted
   algebraic density theorem. The extra polynomial guard is the true
   complement determinant (and any exact chart factors). Every actual
   rational record is separately required to belong to the physical set. -/
namespace RectangularH3.FBOriginalV24
open Matrix
variable {K I N J : Type*} [Field K] [Infinite K] [Fintype N] [DecidableEq N]

structure ActualFrameChart (K I N J:Type*) [Field K] where
  M0 : Matrix N N K
  M1 : Matrix N N K
  M2 : Matrix N N K
  F0 : Matrix I N K
  G : Matrix I N K
  P0 : Matrix N J K
  P1 : Matrix N J K
  P2 : Matrix N J K
  guard : Polynomial K

noncomputable def ActualFrameChart.M (C:ActualFrameChart K I N J):Matrix N N (Polynomial K):=
  C.M0.map Polynomial.C+Polynomial.X•C.M1.map Polynomial.C+Polynomial.X^2•C.M2.map Polynomial.C
noncomputable def ActualFrameChart.H (C:ActualFrameChart K I N J):Matrix I N (Polynomial K):=
  C.F0.map Polynomial.C*C.M0.map Polynomial.C+
    Polynomial.X•(C.G.map Polynomial.C*C.M0.map Polynomial.C+C.F0.map Polynomial.C*C.M1.map Polynomial.C)
noncomputable def ActualFrameChart.P (C:ActualFrameChart K I N J):Matrix N J (Polynomial K):=
  C.P0.map Polynomial.C+Polynomial.X•C.P1.map Polynomial.C+Polynomial.X^2•C.P2.map Polynomial.C
noncomputable def ActualFrameChart.den (C:ActualFrameChart K I N J):Polynomial K:=C.M.det
noncomputable def ActualFrameChart.numerator (C:ActualFrameChart K I N J):Matrix I J (Polynomial K):=
  C.H*C.M.adjugate*C.P

/-- All-q density of true records from full slope coverage on actual
    rational frame charts. The membership hypothesis is the literal
    physical range/kernel/arm statement, not a claim of arbitrary normals. -/
theorem record_dense_of_actual_frame_charts (S:Set (I×J→K)) (b:I×J→K)
    (frames:∀ s:I×J→K, ∃ C:ActualFrameChart K I N J,
      C.M0.det≠0 ∧ C.guard.eval 0≠0 ∧
      (∀ i j,(C.F0*C.P0) i j=b (i,j)) ∧
      (∀ i j,(C.F0*C.P1+C.G*C.P0) i j=s (i,j)) ∧
      ∀ t:K,C.den.eval t≠0→C.guard.eval t≠0→
        (fun ij=>(C.numerator ij.1 ij.2).eval t/C.den.eval t)∈S) :
    ∀ q: MvPolynomial (I×J) K,q≠0→∃x∈S,(MvPolynomial.eval x) q≠0 := by
  classical
  intro q hq
  apply rational_curves_dense S b _ q hq
  intro s
  obtain ⟨C,m0,g0,hbase,hslope,hact⟩:=frames s
  obtain ⟨num,hd,hnum,he⟩:=rational_frame_curve_coefficients C.M0 C.M1 C.M2 C.F0 C.G C.P0 C.P1 C.P2 m0
  change C.den.eval 0≠0 at hd
  change ∀ i j,(num (i,j)).eval 0=C.den.eval 0*(C.F0*C.P1+C.G*C.P0) i j at hnum
  change ∀ x:K,C.den.eval x≠0→∀ i j,(C.numerator i j).eval x/C.den.eval x =
    (C.F0*C.P0) i j+x*(num (i,j)).eval x/C.den.eval x at he
  let den:=C.den*C.guard
  let nums : I×J→Polynomial K:=fun ij=>num ij*C.guard
  refine ⟨den,nums,?_,?_,?_⟩
  · exact mul_ne_zero hd g0
  · rintro ⟨i,j⟩
    simp only [nums,den,Polynomial.eval_mul,hnum,hslope]
    ring
  · intro t ht
    have hPair:C.den.eval t≠0 ∧ C.guard.eval t≠0:=by
      simpa only [den,Polynomial.eval_mul,mul_ne_zero_iff] using ht
    have eq:(fun ij=>b ij+t*(nums ij).eval t/den.eval t)=
      fun ij=>(C.numerator ij.1 ij.2).eval t/C.den.eval t := by
      funext ij
      rcases ij with ⟨i,j⟩
      rw [he t hPair.1 i j,hbase]
      simp only [den,nums,Polynomial.eval_mul]
      field_simp [hPair.1,hPair.2] <;> ring
    rw [eq]
    exact hact t hPair.1 hPair.2

#print axioms record_dense_of_actual_frame_charts
end RectangularH3.FBOriginalV24
