import ResearchVerification.Friedland.EvenSquareGrowth
import ResearchVerification.Friedland.OddBorderWitness

/-! Arithmetic and exact reindexing of the odd square growth step.
The only remaining hypothesis is an actual old-point FreeDetector
with no more than the allowed number of points. -/

namespace ResearchVerification.Friedland.OddSquareGrowth

open TensorBorderGlue
open scoped BigOperators Nat

theorem odd_budget (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m) :
    (2*s+1)*(2*(m-s)+1) ⌈/⌉ 4 ≤ SquareWidthAnchors.expected (2*s+1) m := by
  apply (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr
  have H := SquareWidthAnchors.expected_border_budget (2*s+1) m (by omega) hm
  have he : 2*m-(2*s+1)+2=2*(m-s)+1 := by omega
  rw [he] at H
  exact H

/-- Exact number of points when the ordinary free coordinates are paired
and the distinguished coordinate is treated in groups of up to four. -/
theorem even_ordinary_budget (s n : ℕ) :
    (2*s+1)*n+(2*s+1) ⌈/⌉ 4 =
      ((2*s+1)*(2*(2*n)+1)) ⌈/⌉ 4 := by
  let a := 2*s+1
  let r := a ⌈/⌉ 4
  have hr : a ≤ 4*r := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp le_rfl
  have hprev : 4*(r-1)<a := by
    by_contra! h
    have hh := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr h
    have ha : 0<a := by dsimp [a]; omega
    have hpos : 0<r := by
      by_contra! hz
      have H : r=0 := by omega
      rw [H] at hr
      omega
    change r≤r-1 at hh
    omega
  change a*n+r = (a*(2*(2*n)+1)) ⌈/⌉ 4
  apply le_antisymm
  · by_contra! h
    have hh : (a*(2*(2*n)+1)) ⌈/⌉ 4 ≤ a*n+r-1 := by omega
    have H := (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mp hh
    have hpos : 0<r := by
      by_contra! hz
      have H : r=0 := by omega
      rw [H] at hr
      dsimp [a] at hr
      omega
    rw [show a*n+r-1=a*n+(r-1) by omega,Nat.mul_add] at H
    have he : a*(2*(2*n)+1)=4*(a*n)+a := by ring
    rw [he] at H
    omega
  · apply (ceilDiv_le_iff_le_mul (by decide : 0<(4:ℕ))).mpr
    calc
      a*(2*(2*n)+1)=4*(a*n)+a := by ring
      _ ≤ 4*(a*n)+4*r := Nat.add_le_add_left hr _
      _ = 4*(a*n+r) := by ring

/-- The odd-axis width-two step, conditional only on a free detector
with the correct finite old-coordinate and point cardinalities. -/
theorem odd_width_step_of_detector {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R]
    (s m : ℕ) (hs : 3 ≤ s) (hm : 2*s+1 ≤ m)
    (hD : Fintype.card D=m-s)
    (hR : Fintype.card R≤SquareWidthAnchors.expected (2*s+1) m)
    (t : Fin (2*s+1) → ℂ) (ht : Function.Injective t)
    (X : R → Fin (2*s+1) → ℂ) (Y Z : R → Option D → ℂ)
    (hdet : OddBorderConormal.FreeDetector t X Y Z)
    (hr : SquareWidthAnchors.expected (2*s+1) (m+2)=
      SquareWidthAnchors.expected (2*s+1) m+(2*s+1))
    (hb : SquareWidthAnchors.BoundedSquare (2*s+1) m) :
    SquareWidthAnchors.BoundedSquare (2*s+1) (m+2) := by
  classical
  let A := Fin (2*s+1)
  let B := OddBorderRadial.Old s D
  let r := SquareWidthAnchors.expected (2*s+1) m
  let P := Fin (r-Fintype.card R)
  let R' := R ⊕ P
  let eb : Fin m ≃ B := Fintype.equivOfCardEq (by
    simp [B,OddBorderRadial.Old,hD]
    omega)
  let er : Fin r ≃ R' := Fintype.equivOfCardEq (by
    simp [R',P]
    omega)
  have e (i : A) : Fin (2*s) ≃ {j : A // j≠i} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
      simp [A])
  have hborder0 := OddBorderWitness.odd_border s hs t ht e X Y Z hdet
  have hborder : BorderWitness (A:=A) (B:=B) (H:=Fin 2) (R:=R') (S:=A) :=
    EvenSquareGrowth.pad_border (P:=P) hborder0
  have hbase : GenericSquareGrowth.Spans A B R' :=
    GenericSquareGrowth.reindex (Equiv.refl A) eb.symm er.symm
      (GenericSquareGrowth.spans_of_bounded _ _ hb)
  have hfull := GenericSquareGrowth.grow_spans hbase hborder
  let eB : Fin (m+2) ≃ Axis B (Fin 2) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,← Fintype.card_congr eb]
    simp)
  let eR : Fin (SquareWidthAnchors.expected (2*s+1) (m+2)) ≃ Pt R' A :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,hr,Fintype.card_sum,← Fintype.card_congr er]
      simp [r,A])
  exact GenericSquareGrowth.bounded_of_spans _ _
    (GenericSquareGrowth.reindex (Equiv.refl A) eB eR hfull)

#print axioms odd_budget
#print axioms even_ordinary_budget
#print axioms odd_width_step_of_detector

end ResearchVerification.Friedland.OddSquareGrowth
