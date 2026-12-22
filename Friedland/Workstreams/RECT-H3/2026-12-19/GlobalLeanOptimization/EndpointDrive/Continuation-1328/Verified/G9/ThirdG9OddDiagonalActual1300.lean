import ThirdG9LiteralPairDual0945
import ThirdG9StepBLiteralBins0857

namespace RectangularH3.ThirdG9
open Matrix
noncomputable section

/-- Every radial diagonal in each paired slice is an original column in
the bin, regardless of the mark's owner. Consequently all ordinary
diagonals and both distinguished radial tests are available in the
actual augmented annihilator; there is no extra hidden diagonal input. -/
theorem g9_odd_diagonal_actual1300 {a b c r : ℕ} {S B : Type*}
    [Fintype S] [DecidableEq B]
    (recv : Fin c → B) (b0 : B) (P Q : Fin c) (hne : P≠Q)
    (hP : recv P=b0) (hQ : recv Q=b0)
    (own : Fin r → Fin c) (star : Fin r → Option B)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (extra : Fin r → Fin c → ℂ)
    (l k : S → Fin r) (rev : S → Bool) (i : Fin r) (v : Fin a → ℂ) (z : Fin b → ℂ)
    (w : G9PairRow0945 a b c P Q → ℂ)
    (h : (g9PairAugment0857 {P,Q}
      (Subtype.val : G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l b0 →
        G9Col0412 a b c r S) x y own extra l k rev i P Q v z)ᵀ.mulVec w=0) :
    ∀ m, g9PairSliceEval0945 w P (by simp) (x m) (y m)=0 ∧
      g9PairSliceEval0945 w Q (by simp) (x m) (y m)=0 := by
  classical
  intro m
  let U := G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l b0
  let p : U := ⟨.inl (m,.inr (.inr P)), by change some (recv P)=some b0; rw [hP]⟩
  let q : U := ⟨.inl (m,.inr (.inr Q)), by change some (recv Q)=some b0; rw [hQ]⟩
  have hp := g9_pair_literal_column_dual0945 (Subtype.val : U → _) x y own extra l k rev
    i P Q hne v z w h (.inl p)
  have hq := g9_pair_literal_column_dual0945 (Subtype.val : U → _) x y own extra l k rev
    i P Q hne v z w h (.inl q)
  exact ⟨by simpa [p,g9PhysicalFactors0945,Pi.single_apply,hne.symm] using hp,
    by simpa [q,g9PhysicalFactors0945,Pi.single_apply,hne] using hq⟩

end
end RectangularH3.ThirdG9
