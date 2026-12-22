import X2GenericRankOrbits0113
import X2CotypeLiteralTests1352
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RectangularH3.X2
open Matrix MvPolynomial Module RectangularH3.Contact

variable {K : Type*} [Field K] {G : Type*} {b : ℕ} {m : G → ℕ}

abbrev CotypeCoord1352 (G : Type*) (b : ℕ) (m : G → ℕ) :=
  Σ g, Fin b × Fin (m g)

noncomputable def cotypeOwnerRaw1352 (g : G) :
    Matrix (Fin b) (Fin (m g)) (MvPolynomial (CotypeCoord1352 G b m) K) :=
  Matrix.of fun i j => X ⟨g,i,j⟩

def cotypeOwnerEval1352 (x : CotypeCoord1352 G b m → K) (g : G) :
    Matrix (Fin b) (Fin (m g)) K := Matrix.of fun i j => x ⟨g,i,j⟩

@[simp] theorem cotype_owner_eval1352 (x : CotypeCoord1352 G b m → K) (g : G) :
    (cotypeOwnerRaw1352 g).map (eval x) = cotypeOwnerEval1352 x g := by
  ext i j
  simp only [Matrix.map_apply,cotypeOwnerRaw1352,cotypeOwnerEval1352,Matrix.of_apply,eval_X]

theorem cotype_pair_eval1352 (x : CotypeCoord1352 G b m → K) (g h : G) :
    (fromCols (cotypeOwnerRaw1352 g) (cotypeOwnerRaw1352 h)).map (eval x) =
      fromCols (cotypeOwnerEval1352 x g) (cotypeOwnerEval1352 x h) := by
  ext i j
  cases j <;> simp only [Matrix.map_apply,fromCols_apply_inl,fromCols_apply_inr,
    cotypeOwnerRaw1352,cotypeOwnerEval1352,Matrix.of_apply,eval_X]

theorem cotype_triple_eval1352 (x : CotypeCoord1352 G b m → K) (g h k : G) :
    (cotypeTriple1352 (cotypeOwnerRaw1352 g) (cotypeOwnerRaw1352 h) (cotypeOwnerRaw1352 k)).map (eval x) =
      cotypeTriple1352 (cotypeOwnerEval1352 x g) (cotypeOwnerEval1352 x h) (cotypeOwnerEval1352 x k) := by
  ext i j
  rcases i with (i|i) <;> rcases j with (j|(j|j)) <;>
    simp only [Matrix.map_apply,cotypeTriple1352,fromRows_apply_inl,fromRows_apply_inr,
      fromCols_apply_inl,fromCols_apply_inr,cotypeOwnerRaw1352,cotypeOwnerEval1352,
      Matrix.of_apply,Matrix.neg_apply,Matrix.zero_apply,map_neg,map_zero,eval_X]

/-- Full column rank of an actual rectangular bank has a principal
open on the same raw variable space. -/
theorem cotype_injective_generic1352 {σ I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ K))
    (h : ∃ x : σ → K, Function.Injective (M.map (eval x)).mulVec) :
    Generic (fun x => Function.Injective (M.map (eval x)).mulVec) := by
  obtain ⟨x₀,h₀⟩ := h
  have hR : (M.map (eval x₀)).rank = Module.finrank K (J → K) :=
    LinearMap.finrank_range_of_inj (f:=(M.map (eval x₀)).mulVecLin) h₀
  apply (generic_rank_at_least_witness_0113 M x₀).mono
  intro x hx
  rw [hR] at hx
  have ht := LinearMap.finrank_range_add_finrank_ker (M.map (eval x)).mulVecLin
  have hK : Module.finrank K (LinearMap.ker (M.map (eval x)).mulVecLin) = 0 := by
    change Module.finrank K (J → K) ≤ Module.finrank K
      (LinearMap.range (M.map (eval x)).mulVecLin) at hx
    omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hK)

section
variable [DecidableEq G]

private def cotypeRawTable1352 (A : ∀ g, Matrix (Fin b) (Fin (m g)) K) :
    CotypeCoord1352 G b m → K := fun q => A q.1 q.2.1 q.2.2

theorem cotype_one_point1352 (g : G) (A : Matrix (Fin b) (Fin (m g)) K) :
    ∃ x : CotypeCoord1352 G b m → K, cotypeOwnerEval1352 x g = A := by
  refine ⟨cotypeRawTable1352 (Function.update (fun _ => 0) g A),?_⟩
  ext i j
  simp [cotypeOwnerEval1352,cotypeRawTable1352]

theorem cotype_pair_point1352 (g h : G) (hgh : g ≠ h)
    (A : Matrix (Fin b) (Fin (m g)) K) (B : Matrix (Fin b) (Fin (m h)) K) :
    ∃ x : CotypeCoord1352 G b m → K,
      cotypeOwnerEval1352 x g = A ∧ cotypeOwnerEval1352 x h = B := by
  refine ⟨cotypeRawTable1352 (Function.update (Function.update (fun _ => 0) g A) h B),?_,?_⟩
  · ext i j
    simp [cotypeOwnerEval1352,cotypeRawTable1352,Function.update_of_ne hgh]
  · ext i j
    simp [cotypeOwnerEval1352,cotypeRawTable1352]

theorem cotype_triple_point1352 (g h k : G) (hgh : g ≠ h) (hgk : g ≠ k) (hhk : h ≠ k)
    (A : Matrix (Fin b) (Fin (m g)) K) (B : Matrix (Fin b) (Fin (m h)) K)
    (C : Matrix (Fin b) (Fin (m k)) K) :
    ∃ x : CotypeCoord1352 G b m → K,
      cotypeOwnerEval1352 x g = A ∧ cotypeOwnerEval1352 x h = B ∧ cotypeOwnerEval1352 x k = C := by
  refine ⟨cotypeRawTable1352 (Function.update (Function.update (Function.update (fun _ => 0) g A) h B) k C),?_,?_,?_⟩
  · ext i j
    simp [cotypeOwnerEval1352,cotypeRawTable1352,Function.update_of_ne hgk,Function.update_of_ne hgh]
  · ext i j
    simp [cotypeOwnerEval1352,cotypeRawTable1352,Function.update_of_ne hhk]
  · ext i j
    simp [cotypeOwnerEval1352,cotypeRawTable1352]

end

#print axioms cotype_owner_eval1352
#print axioms cotype_pair_eval1352
#print axioms cotype_triple_eval1352
#print axioms cotype_injective_generic1352
#print axioms cotype_one_point1352
#print axioms cotype_pair_point1352
#print axioms cotype_triple_point1352
end RectangularH3.X2
