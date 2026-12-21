import ThirdG7LiteralFixedPivot2018
import ThirdG7ActualPairedInput1828

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I J P T : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] [Fintype T] [LinearOrder T] {m : ℕ}

abbrev G7OriginalPivotCodes (P A : Type*) [Fintype P] :=
  Σ p : Fin (Fintype.card P+1), Σ q : Fin (Fintype.card P+1), G7LiteralFixedPivot P A p.val q.val

/-- The earlier physical path receipt chooses a code in a genuinely finite
type at each original label. Continuous values are not part of the code.
The old point satisfies all four tests exactly, so the fixed denominator
for that code (from `g7_fixed_literal_pivot_open`) is admissible. -/
theorem g7_select_original_pivot_code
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
        ((N.map (g7PathEval d z hd)) *ᵥ fun b => g7PathEval d z hd (Y i b)) = 0)
    (j : T) :
    let f := g7PathEval d z hd
    let M := N.map f
    let U := fun j i => f (X j i)
    let V := fun j i => f (Y j i)
    let L := g7PathPrefixLeft d N c sel X j
    let R := g7PathPrefixRight d N r c sel Y j
    ∃ code : G7OriginalPivotCodes P (EarlierChosen sel j),
      code.1.val = (g7PrefixL M c sel U j).rank ∧
      code.2.1.val = (g7PrefixR M r c sel V j).rank ∧
      (∀ i, f (g7PrefixPivotDetTape d L R code.2.2.c i) ≠ 0) ∧
      f (g7RightStackedTape d L code.2.2.c code.2.2.rr code.2.2.cc) ≠ 0 := by
  classical
  dsimp only
  let f := g7PathEval d z hd
  let M := N.map f
  let U := fun j i => f (X j i)
  let V := fun j i => f (Y j i)
  let p := (g7PrefixL M c sel U j).rank
  let q := (g7PrefixR M r c sel V j).rank
  have hp' : p < Fintype.card P+1 :=
    Nat.lt_succ_of_le (g7PrefixL M c sel U j).rank_le_card_height
  have hq' : q < Fintype.card P+1 :=
    Nat.lt_succ_of_le (g7PrefixR M r c sel V j).rank_le_card_width
  obtain ⟨C,rr,cc,a,ha,hU,hV⟩ := g7_actual_paired_path_input d z hd N r c hp sel X Y hr hdiag hstar
  let i : Fin (Fintype.card P+1) := ⟨p,hp'⟩
  let k : Fin (Fintype.card P+1) := ⟨q,hq'⟩
  refine ⟨⟨i,k,⟨C j,rr j,cc j⟩⟩,rfl,rfl,?_,?_⟩
  · intro l
    have hu := (hU j l).map (g7PathEval (d*a) z ha)
    rw [g7_path_eval_extend d a z hd ha] at hu
    exact isUnit_iff_ne_zero.mp hu
  · have hv := (hV j).map (g7PathEval (d*a) z ha)
    rw [g7_path_eval_extend d a z hd ha] at hv
    exact isUnit_iff_ne_zero.mp hv

#print axioms g7_select_original_pivot_code
end RectangularH3.ThirdG9
