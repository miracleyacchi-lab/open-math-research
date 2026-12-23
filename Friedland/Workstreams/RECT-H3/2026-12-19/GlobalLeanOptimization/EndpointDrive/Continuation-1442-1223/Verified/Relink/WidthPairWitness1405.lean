import WidthPairRankOpen1405
import WidthSecuredBank1405
import WidthLowConormal1405
import WidthActiveEval1405
import WidthPairDerivativeScalar1405
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- Actual same-raw data for one paired high/low. All incidence
banks are original subsets of E, with the genuine secured label.
The arithmetic is exactly the accepted width-exception budget. -/
theorem pair_witness1405 {E A B C : Type}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq E] [DecidableEq A]
    (f g : E→A) (s : A→ℂ) (hs : Function.Injective s) (i l : A) (sec : E)
    (hi : edgeInc1405 f g i sec) (hl : ¬edgeInc1405 f g l sec)
    (hNo : ∀ e, ¬(edgeInc1405 f g i e ∧ edgeInc1405 f g l e))
    {k a b c : ℕ} (ha : Fintype.card A=a)
    (hb : Fintype.card (Unit⊕B)=b) (hc : Fintype.card C=c)
    (hBC : b≤c) (hkB : k+1≤b) (hSpan : b+1≤2*k) (hSum : b+c-2*k=a-1)
    (hdH : Fintype.card {e // edgeInc1405 f g i e}=k+1)
    (hdL : Fintype.card {e // edgeInc1405 f g l e}=k) :
    let inc := edgeInc1405 f g
    ∃ v : WidthRaw E A (Unit⊕B) C→ℂ,
      Function.Surjective ((activeRowMatrix1338 inc s i).map (eval v)).mulVec ∧
      Function.Surjective ((Matrix.fromCols (activeRowMatrix1338 inc s l)
        (securedYColumn1302 sec)).map (eval v)).mulVec ∧
      ∃ u : ActiveRowCol1338 inc i→ℂ,
      ((activeRowMatrix1338 inc s i).map (eval v)).mulVec u=0 ∧
      (∃ j : {j // j≠i},u (.inr (.inr j))≠0) ∧
      ∃ q : RowIndex (Unit⊕B) C→ℂ,
      ((activeRowMatrix1338 inc s l).map (eval v))ᵀ.mulVec q=0 ∧
      dotProduct q (securedYVec1405 v sec)≠0 ∧
      ∃ ω : Unit⊕B→ℂ,∃ bH : {e // inc i e}→ℂ,∃ bL : {e // inc l e}→ℂ,
        ((oldYPoly1302 (fun e : {e // inc i e}=>e.val)).map (eval v)).mulVec bH=ω ∧
        ((oldYPoly1302 (fun e : {e // inc l e}=>e.val)).map (eval v)).mulVec bL=ω ∧
        bH ⟨sec,hi⟩=1 := by
  classical
  let inc := edgeInc1405 f g
  change Fintype.card {e // inc i e}=k+1 at hdH
  change Fintype.card {e // inc l e}=k at hdL
  let P:={x : E // inc i x ∧ x≠sec}
  let Q:={x : E // inc l x}
  let f0 : P→E := Subtype.val
  let g0 : Q→E := Subtype.val
  have hF : Function.Injective (Sum.elim (fun _ : Unit=>sec) f0) := by
    intro x y h
    rcases x with ⟨⟩|x <;> rcases y with ⟨⟩|y
    · rfl
    · exact False.elim (y.property.2 h.symm)
    · exact False.elim (x.property.2 h)
    · exact congrArg Sum.inr (Subtype.ext h)
  have hG : Function.Injective (Sum.elim (fun _ : Unit=>sec) g0) := by
    intro x y h
    rcases x with ⟨⟩|x <;> rcases y with ⟨⟩|y
    · rfl
    · have hh : sec=y.val := h
      exact False.elim (hl (hh.symm ▸ y.property))
    · have hh : x.val=sec := h
      exact False.elim (hl (hh ▸ x.property))
    · exact congrArg Sum.inr (Subtype.ext h)
  have hD : Function.Injective (Sum.elim f0 g0) := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · have hh : x.val=y.val := h
      exact False.elim (hNo x.val ⟨x.property.1,hh.symm ▸ y.property⟩)
    · have hh : x.val=y.val := h
      exact False.elim (hNo x.val ⟨hh.symm ▸ y.property.1,x.property⟩)
    · exact congrArg Sum.inr (Subtype.ext h)
  let P0 := securedBankEquiv1405 inc i sec hi
  have hP : 1+Fintype.card P=k+1 := by
    have h:=Fintype.card_congr P0
    simpa only [Fintype.card_sum,Fintype.card_unit,hdH] using h
  have hB0 : 1+Fintype.card B=b := by simpa only [Fintype.card_sum,Fintype.card_unit] using hb
  have hHigh : b-(k+1)+(c-(k+1))+1≤a-1 := by omega
  have hLow : Fintype.card B-k+(c-k)+1≤a-1 := by omega
  obtain ⟨v,hFH,hFL,hY,hZ,hYF,hYG,hYSpan⟩:=pair_rank_open1405 (B:=B) (C:=C) inc s hs i l sec hl f0 g0 hF hG hD
    (by simpa only [ha,hb,hc,hdH] using hHigh)
    (by simpa only [ha,hc,hdL] using hLow)
    (by rw [hdH,hb];omega) (by rw [hdH,hc];omega)
    (by rw [hb,hP];omega) (by rw [hb]; change 1+Fintype.card {e//inc l e}≤b;rw [hdL];omega)
    (by rw [hb]; change b≤Fintype.card P+Fintype.card {e//inc l e};rw [hdL];omega)
  have hAH := active_row_surj1338 inc s i v hFH
  have hAL := active_low_aug_surj1405 inc s l sec v hFL
  have hcH : Fintype.card (RowIndex (Unit⊕B) C)<Fintype.card (ActiveRowCol1338 inc i) := by
    simp only [RowIndex,ActiveRowCol1338,Fintype.card_sum,Fintype.card_unit,
      Fintype.card_subtype_compl,Fintype.card_subtype_eq,hB0,hc,hdH,ha]
    omega
  have hcL : Fintype.card (ActiveRowCol1338 inc l)<Fintype.card (RowIndex (Unit⊕B) C) := by
    simp only [RowIndex,ActiveRowCol1338,Fintype.card_sum,Fintype.card_unit,
      Fintype.card_subtype_compl,Fintype.card_subtype_eq,hB0,hc,hdL,ha]
    omega
  obtain ⟨u,hu,hForeign⟩:=high_kernel_actual1338 inc s i v hcH hY hZ
  have hAL' : Function.Surjective (Matrix.fromCols ((activeRowMatrix1338 inc s l).map (eval v))
      (Matrix.of (fun j (_:Unit)=>securedYVec1405 v sec j))).mulVec := by
    have hM : (Matrix.fromCols (activeRowMatrix1338 inc s l)
        (securedYColumn1302 sec)).map (eval v)=
        Matrix.fromCols ((activeRowMatrix1338 inc s l).map (eval v))
          ((securedYColumn1302 sec).map (eval v)) := by
      ext j (x|x) <;> rfl
    rw [hM,securedYColumn_eval1405 v sec] at hAL
    exact hAL
  obtain ⟨q,hq,hqy⟩:=low_conormal_actual1405 _ (securedYVec1405 v sec) hcL hAL'
  obtain ⟨ω,bH,bL,hBH,hBL,hB1,_,_⟩ := omega_at_raw1405 sec f0 g0 v hYSpan hYF hYG
  obtain ⟨hRead,h1⟩ := securedBank_coeff_read1405 inc i sec hi v bH
  refine ⟨v,hAH,hAL,u,hu,hForeign,q,hq,hqy,ω,bH ∘ P0.symm,bL,?_,hBL,?_⟩
  · exact hRead.trans hBH
  · exact h1.trans hB1

#print axioms pair_witness1405
end RectangularH3.WidthStep
