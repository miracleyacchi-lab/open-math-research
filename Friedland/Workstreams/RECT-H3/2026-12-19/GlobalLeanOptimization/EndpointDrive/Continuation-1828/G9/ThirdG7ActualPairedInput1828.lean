import ThirdG7PathPrefixInput1828
import ThirdG7RightPrefixDomain1828

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P]
  [DecidableEq P] [Fintype T] [LinearOrder T] {m : ℕ}

/-- A single rational specialization of the literal raw donor roster
provides one open localization with both exact stacked physical pivots
for every original prefix. -/
theorem g7_actual_paired_path_input
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (N : Matrix I J (Localization.Away d)) (r : P → I) (c : P → J)
    (hp : IsUnit (N.submatrix r c).det) (sel : T → Prop) [DecidablePred sel]
    (X : T → I → Localization.Away d) (Y : T → J → Localization.Away d)
    (hr : (N.map (g7PathEval d z hd)).rank = Fintype.card P)
    (hdiag : ∀ j, dotProduct (fun i => g7PathEval d z hd (X j i))
      ((N.map (g7PathEval d z hd)) *ᵥ fun i => g7PathEval d z hd (Y j i)) = 0)
    (hstar : ∀ i j, i < j → sel i →
      dotProduct (fun a => g7PathEval d z hd (X i a))
        ((N.map (g7PathEval d z hd)) *ᵥ fun b => g7PathEval d z hd (Y j b)) = 0 ∧
      dotProduct (fun a => g7PathEval d z hd (X j a))
        ((N.map (g7PathEval d z hd)) *ᵥ fun b => g7PathEval d z hd (Y i b)) = 0) :
    let f := g7PathEval d z hd
    let M := N.map f
    let U := fun j i => f (X j i)
    let V := fun j i => f (Y j i)
    let p := fun j => (g7PrefixL M c sel U j).rank
    let q := fun j => (g7PrefixR M r c sel V j).rank
    ∃ (C : ∀ j, G7LiteralPrefixPivots P (EarlierChosen sel j) (p j) (q j))
      (rr : ∀ j, Fin (q j+p j) → Fin (q j) ⊕ Fin (p j))
      (cc : ∀ j, Fin (q j+p j) ↪ P) (a : MvPolynomial (Fin m) K),
      eval z (d*a) ≠ 0 ∧
      (∀ j i, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a)
        (g7PrefixPivotDetTape d (g7PathPrefixLeft d N c sel X j)
          (g7PathPrefixRight d N r c sel Y j) (C j) i))) ∧
      (∀ j, IsUnit ((IsLocalization.Away.awayToAwayRight (S := Localization.Away d)
        (P := Localization.Away (d*a)) d a)
        (g7RightStackedTape d (g7PathPrefixLeft d N c sel X j) (C j) (rr j) (cc j)))) := by
  classical
  dsimp only
  obtain ⟨hO,C,b,hb,hU⟩ := g7_literal_path_input_from_raw d z hd N r c hp sel X Y hr hdiag hstar
  let L := g7PathPrefixLeft d N c sel X
  let R := g7PathPrefixRight d N r c sel Y
  have hOld (j : T) (i : Fin 3) :
      g7PathEval d z hd (g7PrefixPivotDetTape d (L j) (R j) (C j) i) ≠ 0 := by
    have h := (hU j i).map (g7PathEval (d*b) z hb)
    have he := g7_path_eval_extend d b z hd hb
      (g7PrefixPivotDetTape d (L j) (R j) (C j) i)
    exact isUnit_iff_ne_zero.mp (he ▸ h)
  obtain ⟨rr,cc,a,ha,hLeft,hRight⟩ := g7_paired_prefix_domains sel d z hd
    L R _ _ C hO hOld
  exact ⟨C,rr,cc,a,ha,hLeft,hRight⟩

#print axioms g7_actual_paired_path_input
end RectangularH3.ThirdG9
