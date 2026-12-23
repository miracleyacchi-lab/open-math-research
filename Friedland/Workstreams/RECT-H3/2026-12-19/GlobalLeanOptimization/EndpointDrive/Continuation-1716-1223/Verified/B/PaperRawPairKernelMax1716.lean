import PaperRawPairKernelPerm1716
import Mathlib.Data.Nat.Find

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap MvPolynomial RectangularH3.SharedSpine
noncomputable section

variable {O : Type} [Fintype O] {a b r : ℕ}

def paperRawPairLayer1716 (mu : ℕ) (u : PaperRawPairVars1716 a b r O→ℂ)
    (F : PaperRawFVars1716 a b r→ℂ) : Prop :=
  ((paperRawKernelPoly1716 a b r O).map (eval u)).rank=mu ∧
    ((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0

def paperRawSupportRank1716 (u : PaperRawPairVars1716 a b r O→ℂ)
    (F : PaperRawFVars1716 a b r→ℂ) :=
  ((paperRawSupportProbe1716 a b r O).map (eval (Sum.elim u F))).rank

def paperRawOwnerRank1716 (u : PaperRawPairVars1716 a b r O→ℂ)
    (F : PaperRawFVars1716 a b r→ℂ) (i : Fin r) :=
  ((paperRawOwnerProbe1716 a b r O i).map (eval (Sum.elim u F))).rank

/-- On the genuine common maximum-rank original kernel family, select
one support dimension p and one maximal restriction rank w, simultaneously
at every original owner label and with the *prescribed* nonzero test.
No separate arbitrary K_i are introduced. -/
theorem paper_raw_pair_kernel_maxima1716 (mu : ℕ) (hr : 0<r)
    (hMax : ∀ u : PaperRawPairVars1716 a b r O→ℂ,
      ((paperRawKernelPoly1716 a b r O).map (eval u)).rank≤mu)
    (q : MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ)
    (hHit : paperKernelHit1550 (paperRawKernelPoly1716 a b r O) mu q) :
    ∃ p w : ℕ, ∃ (u : PaperRawPairVars1716 a b r O→ℂ) (F : PaperRawFVars1716 a b r→ℂ),
      paperRawPairLayer1716 mu u F ∧ eval (Sum.elim u F) q≠0 ∧
      paperRawSupportRank1716 u F=p ∧
      (∀ i,paperRawOwnerRank1716 u F i=w) ∧
      (∀ (v : PaperRawPairVars1716 a b r O→ℂ) (G : PaperRawFVars1716 a b r→ℂ),paperRawPairLayer1716 mu v G→paperRawSupportRank1716 v G≤p) ∧
      ∀ (v : PaperRawPairVars1716 a b r O→ℂ) (G : PaperRawFVars1716 a b r→ℂ),paperRawPairLayer1716 mu v G→paperRawSupportRank1716 v G=p→
        ∀ i,paperRawOwnerRank1716 v G i≤w := by
  classical
  let P (n : ℕ) := ∃ (u : PaperRawPairVars1716 a b r O→ℂ) (F : PaperRawFVars1716 a b r→ℂ),
    paperRawPairLayer1716 mu u F ∧ paperRawSupportRank1716 u F=n
  let p := Nat.findGreatest P r
  obtain ⟨u0,F0,hM0,hF0,hNZ0⟩ := hHit
  have hP0 : P (paperRawSupportRank1716 u0 F0) := ⟨u0,F0,⟨hM0,hF0⟩,rfl⟩
  have hPr (v : PaperRawPairVars1716 a b r O→ℂ) (G : PaperRawFVars1716 a b r→ℂ) :
      paperRawSupportRank1716 v G≤r := by
    change ((paperRawSupportProbe1716 a b r O).map (eval (Sum.elim v G))).rank≤r
    simpa using Matrix.rank_le_card_width ((paperRawSupportProbe1716 a b r O).map (eval (Sum.elim v G)))
  have hP : P p := Nat.findGreatest_spec (hPr u0 F0) hP0
  obtain ⟨up,Fp,hLp,hp⟩ := hP
  have hPmax (v : PaperRawPairVars1716 a b r O→ℂ) (G : PaperRawFVars1716 a b r→ℂ)
      (hL : paperRawPairLayer1716 mu v G) : paperRawSupportRank1716 v G≤p :=
    Nat.le_findGreatest (hPr v G) (show P (paperRawSupportRank1716 v G) from ⟨v,G,hL,rfl⟩)
  let W (n : ℕ) := ∃ (u : PaperRawPairVars1716 a b r O→ℂ) (F : PaperRawFVars1716 a b r→ℂ),
    paperRawPairLayer1716 mu u F ∧ paperRawSupportRank1716 u F=p ∧
      ∃ i : Fin r,paperRawOwnerRank1716 u F i=n
  let w := Nat.findGreatest W r
  let i0 : Fin r := ⟨0,hr⟩
  have hW0 : W (paperRawOwnerRank1716 up Fp i0) := ⟨up,Fp,hLp,hp,i0,rfl⟩
  have hWr (v : PaperRawPairVars1716 a b r O→ℂ) (G : PaperRawFVars1716 a b r→ℂ) (i : Fin r) :
      paperRawOwnerRank1716 v G i≤r := by
    change ((paperRawOwnerProbe1716 a b r O i).map (eval (Sum.elim v G))).rank≤r
    simpa using Matrix.rank_le_card_width ((paperRawOwnerProbe1716 a b r O i).map (eval (Sum.elim v G)))
  have hW : W w := Nat.findGreatest_spec (hWr up Fp i0) hW0
  obtain ⟨uw,Fw,hLw,hpw,jw,hw⟩ := hW
  have hWmax (v : PaperRawPairVars1716 a b r O→ℂ) (G : PaperRawFVars1716 a b r→ℂ)
      (hL : paperRawPairLayer1716 mu v G) (hP' : paperRawSupportRank1716 v G=p) (i : Fin r) :
      paperRawOwnerRank1716 v G i≤w :=
    Nat.le_findGreatest (hWr v G i) (show W (paperRawOwnerRank1716 v G i) from ⟨v,G,hL,hP',i,rfl⟩)
  let Row : Unit⊕Fin r→Type := Sum.elim (fun _=>Fin a×Fin b) (fun _=>MarkPairArm a b r)
  let _ : ∀ i,Fintype (Row i) := fun i=>by
    cases i with
    | inl j => change Fintype (Fin a×Fin b); infer_instance
    | inr j => change Fintype (MarkPairArm a b r); infer_instance
  let probe : ∀i,Matrix (Row i) (Fin r)
      (MvPolynomial (PaperRawPairVars1716 a b r O⊕PaperRawFVars1716 a b r) ℂ) :=
    fun i=>match i with
    | .inl _=>paperRawSupportProbe1716 a b r O
    | .inr j=>paperRawOwnerProbe1716 a b r O j
  let bound : Unit⊕Fin r→ℕ := Sum.elim (fun _=>p) (fun _=>w)
  have hTests : ∀i,∃ (u : PaperRawPairVars1716 a b r O→ℂ) (F : PaperRawFVars1716 a b r→ℂ),
      ((paperRawKernelPoly1716 a b r O).map (eval u)).rank=mu ∧
      ((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0 ∧
      ((probe i).map (eval (Sum.elim u F))).rank=bound i := by
    rintro (i|i)
    · exact ⟨up,Fp,hLp.1,hLp.2,hp⟩
    · let s := Equiv.swap i jw
      let u' := uw ∘ paperRawPairPerm1716 s
      let F' := Fw ∘ paperRawFPerm1716 s
      have hh := paperRawPairKernelPerm1716 uw Fw s
      refine ⟨u',F',hh.1.trans hLw.1,hh.2.1 hLw.2,?_⟩
      change paperRawOwnerRank1716 u' F' i=w
      have hR := hh.2.2.2 i
      rw [show s i=jw from Equiv.swap_apply_left i jw] at hR
      exact hR.trans hw
  obtain ⟨u,F,hMu,hF,hNZ,hRows⟩ := paper_actual_kernel_rank_tests1550
    (paperRawKernelPoly1716 a b r O) mu hMax q ⟨u0,F0,hM0,hF0,hNZ0⟩ probe bound hTests
  have hL : paperRawPairLayer1716 mu u F := ⟨hMu,hF⟩
  have hP' : paperRawSupportRank1716 u F=p :=
    le_antisymm (hPmax u F hL) (hRows (.inl ()))
  refine ⟨p,w,u,F,hL,hNZ,hP',?_,hPmax,hWmax⟩
  intro i
  exact le_antisymm (hWmax u F hL hP' i) (hRows (.inr i))

#print axioms paper_raw_pair_kernel_maxima1716
end
end RectangularH3.PaperPencil
