import CoreFanFoldedDerivative354
import SmallWideCoreIndexGraph156

/-! Normalize actual spanning frames for a nested contact flag and
identify their covectors with the exact coordinates fed to the
retained-cell derivative. The two complements are fixed at the seed;
the original frames differ only by invertible changes of basis. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section

theorem fan_flag_graph_coords358
    {Q I H : Type} [Fintype Q] [Fintype I] [Fintype H] [DecidableEq Q] [DecidableEq I]
    (F B : Matrix Q I ℂ) (L : Matrix I Q ℂ)
    (U : Matrix Q H ℂ) (K : Matrix H Q ℂ)
    (hL : L*F=1) (hK : U*K=1-F*L) (hdet : (L*B).det ≠ 0) :
    ∃ N : Matrix Q I ℂ, L*N=1 ∧ N*(L*B)=B ∧ N=F+U*(K*N) := by
  obtain ⟨N,hN,hB,_,_⟩ := core_graph_model156 F B L hL hdet
  refine ⟨N,hN,hB,?_⟩
  rw [← Matrix.mul_assoc,hK,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hN,Matrix.mul_one]
  abel

theorem fan_nested_flag_read358 {Q : Type} {k w g E : ℕ}
    (Z : Matrix Q (Fin (w+g)) ℂ) (V : Matrix Q (Fin (E-(w+g))) ℂ)
    (B : Fin k → Matrix (Fin (w+g)) (Fin g) ℂ)
    (D : Fin k → Matrix (Fin (w+g)) (Fin w) ℂ)
    (X : Matrix (Fin (E-(w+g))) (Fin (w+g)) ℂ)
    (Y : Fin k → Matrix (Fin w) (Fin g) ℂ) (i : Fin k) (j : Fin g) (q : Q) :
    ((Z+V*X)*(B i+D i*Y i)) q j =
      fanHighCovector354 (fun a q => Z q a) (fun a q => V q a)
        (fun i j a => B i a j) (fun i d a => D i a d) (X,Y) i j q := by
  simp only [Matrix.mul_apply,Matrix.add_apply,fanHighCovector354,mul_comm]

#print axioms fan_flag_graph_coords358
#print axioms fan_nested_flag_read358
end
end RectangularH3.FortyEight.SmallWide
