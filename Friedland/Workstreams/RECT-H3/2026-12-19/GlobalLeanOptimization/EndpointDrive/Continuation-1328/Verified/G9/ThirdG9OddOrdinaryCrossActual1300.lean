import ThirdG9LiteralPairDual0945
import ThirdG9StepBMaskedBins0857

namespace RectangularH3.ThirdG9
open Matrix
noncomputable section

/-- The literal old-book crossing survives on P and vanishes on Q when
its earlier real label was sent only to P. Symmetrically for Q.  No
new independent variables or selected columns are introduced. -/
theorem g9_odd_ordinary_cross_actual1300 {a b c r : ℕ} {S B : Type*}
    [Fintype S] [DecidableEq B]
    (recv : Fin c → B) (b0 : B) (P Q : Fin c) (hne : P≠Q)
    (hP : recv P=b0) (hQ : recv Q=b0)
    (own : Fin r → Fin c) (star : Fin r → Option B) (target : Fin r → Finset (Fin c))
    (ht : ∀ i k, k∈target i → star i=some (recv k))
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (l k : S → Fin r) (rev : S → Bool) (i : Fin r) (v : Fin a → ℂ) (z : Fin b → ℂ)
    (w : G9PairRow0945 a b c P Q → ℂ)
    (h : (g9PairAugment0857 {P,Q}
      (Subtype.val : G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l b0 →
        G9Col0412 a b c r S) x y own (g9LiteralMaskedExtra0857 target) l k rev i P Q v z)ᵀ.mulVec w=0) :
    ∀ e,
      let x' := if rev e then x (k e) else x (l e)
      let y' := if rev e then y (l e) else y (k e)
      (target (l e)={P} → g9PairSliceEval0945 w P (by simp) x' y'=0) ∧
      (target (l e)={Q} → g9PairSliceEval0945 w Q (by simp) x' y'=0) := by
  classical
  intro e
  dsimp only
  let U := G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l b0
  have hp (hE : target (l e)={P}) : star (l e)=some b0 := by
    rw [←hP]
    apply ht
    simp [hE]
  have hq (hE : target (l e)={Q}) : star (l e)=some b0 := by
    rw [←hQ]
    apply ht
    simp [hE]
  constructor
  · intro hE
    let j : U := ⟨.inr e,hp hE⟩
    have hj := g9_pair_literal_column_dual0945 (Subtype.val : U → _) x y own
      (g9LiteralMaskedExtra0857 target) l k rev i P Q hne v z w h (.inl j)
    cases he : rev e <;>
      simpa [j,g9PhysicalFactors0945,g9LiteralMaskedExtra0857,hE,he,hne.symm] using hj
  · intro hE
    let j : U := ⟨.inr e,hq hE⟩
    have hj := g9_pair_literal_column_dual0945 (Subtype.val : U → _) x y own
      (g9LiteralMaskedExtra0857 target) l k rev i P Q hne v z w h (.inl j)
    cases he : rev e <;>
      simpa [j,g9PhysicalFactors0945,g9LiteralMaskedExtra0857,hE,he,hne] using hj

end
end RectangularH3.ThirdG9
