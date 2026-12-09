import ResearchVerification.Friedland.GenericSquareGrowth
import ResearchVerification.Friedland.EvenBorderWitness

/-! Arbitrary even first-axis width-two growth. Extra old points can be
added without changing the original certificate. This module connects
the universal even border construction to the exact H2 rank and grid. -/

namespace ResearchVerification.Friedland.EvenSquareGrowth

open TensorBorderGlue
open MvPolynomial
open scoped BigOperators

section Padding

variable {A B H R S P : Type}
  [Fintype A] [Fintype B] [Fintype H] [Fintype R] [Fintype S] [Fintype P]
  [DecidableEq A] [DecidableEq B] [DecidableEq H]

def padPoint (t : Pt R S) : Pt (R ⊕ P) S :=
  t.elim (fun r => .inl (.inl r)) Sum.inr

def padCol (c : FullCol A B H R S) : FullCol A B H (R ⊕ P) S :=
  (padPoint c.1,c.2)

/-- Retain every original point and add arbitrarily many zero old points.
The original projected tangent columns are unchanged. -/
theorem pad_border (hb : BorderWitness (A:=A) (B:=B) (H:=H) (R:=R) (S:=S)) :
    BorderWitness (A:=A) (B:=B) (H:=H) (R:=R ⊕ P) (S:=S) := by
  classical
  obtain ⟨x,hx⟩ := hb
  let x' : Param A B H (R ⊕ P) S → ℂ := fun p => match p with
    | .inl (.inl r,d) => x (.inl (r,d))
    | .inl (.inr _,_) => 0
    | .inr v => x (.inr v)
  have hX (t : Pt R S) (i : A) :
      eval x' (xp (padPoint (P:=P) t) i) = eval x (xp t i) := by
    cases t <;> simp [x',xp,padPoint]
  have hY (t : Pt R S) (j : Axis B H) :
      eval x' (yp (padPoint (P:=P) t) j) = eval x (yp t j) := by
    cases t <;> cases j <;> simp [x',yp,padPoint]
  have hZ (t : Pt R S) (k : Axis B H) :
      eval x' (zp (padPoint (P:=P) t) k) = eval x (zp t k) := by
    cases t <;> cases k <;> simp [x',zp,padPoint]
  have he (q : FullRow A B H) (c : FullCol A B H R S) :
      eval x' (fullMatrix q (padCol (P:=P) c)) = eval x (fullMatrix q c) := by
    rcases q with ⟨i,j,k⟩
    rcases c with ⟨t,d⟩
    rcases d with i'|j'|k'
    · by_cases hh : i'=i <;> simp [padCol,fullMatrix,hh,hY,hZ]
    · by_cases hh : j'=j <;> simp [padCol,fullMatrix,hh,hX,hZ]
    · by_cases hh : k'=k <;> simp [padCol,fullMatrix,hh,hX,hY]
  refine ⟨x',?_⟩
  intro T
  obtain ⟨v,hv⟩ := hx T
  let w : FullCol A B H (R ⊕ P) S → ℂ := fun d =>
    ∑ c : FullCol A B H R S, if padCol c=d then v c else 0
  refine ⟨w,?_⟩
  funext q
  change (((fullMatrix (A:=A) (B:=B) (H:=H) (R:=R ⊕ P) (S:=S)).submatrix
    newRow id).map (eval x')).mulVec
      (fun d => ∑ c : FullCol A B H R S, if padCol c=d then v c else 0) q=T q
  rw [mulVec_column_extension]
  simp only [Matrix.map_apply,Matrix.submatrix_apply,id_eq,he]
  exact congrFun hv q

end Padding

/-- The rank budget provides the necessary integer number of old points
for the paired even construction: s(m-s+1). -/
theorem paired_budget (s m : ℕ) (hs : 2 ≤ s) (hm : 2*s ≤ m) :
    s*(m-(s-1)) ≤ SquareWidthAnchors.expected (2*s) m := by
  have H := SquareWidthAnchors.expected_border_budget (2*s) m (by omega) hm
  have he : 2*m-2*s+2 = 2*(m-(s-1)) := by omega
  rw [he] at H
  have H' : 4*(s*(m-(s-1))) ≤ 4*SquareWidthAnchors.expected (2*s) m := by
    calc
      _ = 2*s*(2*(m-(s-1))) := by ring
      _ ≤ _ := H
  omega

/-- The exact even-axis width-two step of the official bounded square
predicate, for every s>=2 and m>=2s, whenever the rank grows by 2s. -/
theorem even_width_step (s m : ℕ) (hs : 2 ≤ s) (hm : 2*s ≤ m)
    (hr : SquareWidthAnchors.expected (2*s) (m+2) =
      SquareWidthAnchors.expected (2*s) m+2*s)
    (hb : SquareWidthAnchors.BoundedSquare (2*s) m) :
    SquareWidthAnchors.BoundedSquare (2*s) (m+2) := by
  classical
  let G := Fin s
  let C := Fin (s-1)
  let D := Fin (m-(s-1))
  let A := EvenBorderConormal.Slice G
  let B := EvenBorderConormal.Old C D
  let r := SquareWidthAnchors.expected (2*s) m
  let P := Fin (r-s*(m-(s-1)))
  let R := (G × D) ⊕ P
  have hbudget : s*(m-(s-1)) ≤ r := paired_budget s m hs hm
  let ea : Fin (2*s) ≃ A := Fintype.equivOfCardEq (by
    simp [A,G,EvenBorderConormal.Slice,Nat.mul_comm])
  let eb : Fin m ≃ B := Fintype.equivOfCardEq (by
    simp [B,C,D,EvenBorderConormal.Old]
    omega)
  let er : Fin r ≃ R := Fintype.equivOfCardEq (by
    simp [R,G,D,P]
    omega)
  have e (i : A) : ReservedBorder.Other i ≃ ReservedBorder.Coeff C :=
    Fintype.equivOfCardEq (by
      change Fintype.card {j : A // ¬j=i} = Fintype.card (Option (C ⊕ C))
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp [A,G,C,EvenBorderConormal.Slice]
      omega)
  have hborder0 := EvenBorderWitness.even_border (G:=G) (C:=C) (D:=D) e
  have hborder : BorderWitness (A:=A) (B:=B) (H:=Fin 2) (R:=R) (S:=A) :=
    pad_border (P:=P) hborder0
  have hbase : GenericSquareGrowth.Spans A B R :=
    GenericSquareGrowth.reindex ea.symm eb.symm er.symm (GenericSquareGrowth.spans_of_bounded _ _ hb)
  have hfull := GenericSquareGrowth.grow_spans hbase hborder
  let eB : Fin (m+2) ≃ Axis B (Fin 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,← Fintype.card_congr eb]
    simp)
  let eR : Fin (SquareWidthAnchors.expected (2*s) (m+2)) ≃ Pt R A :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,hr,Fintype.card_sum,← Fintype.card_congr er,
        ← Fintype.card_congr ea]
      simp [r])
  exact GenericSquareGrowth.bounded_of_spans _ _
    (GenericSquareGrowth.reindex ea eB eR hfull)

/-- For a fixed even first axis the finite anchor witnesses are now the
only additional hypotheses of the all-width conclusion. -/
theorem even_all_widths_of_anchors (s : ℕ) (hs : 2 ≤ s)
    (hseed : ∀ m, SquareWidthAnchors.Anchor (2*s) m →
      m ≤ 2*s+2*s*(2*s-2)*(2*s-2)+1 → SquareWidthAnchors.BoundedSquare (2*s) m) :
    ∀ m, 2*s ≤ m → SquareWidthAnchors.BoundedSquare (2*s) m := by
  exact SquareWidthAnchors.all_widths_of_anchors (2*s) (by omega)
    (SquareWidthAnchors.BoundedSquare (2*s)) hseed
    (fun m hm hr hb => even_width_step s m hs hm hr hb)

#print axioms pad_border
#print axioms even_width_step
#print axioms even_all_widths_of_anchors

end ResearchVerification.Friedland.EvenSquareGrowth
