import CoreFanMotionJointRank306
import CoreFanLiteralContactSum302

/-! At the terminal flag depth, all original product rows and the
selected first-axis slices span the whole pair space on a genuine
principal open. The witness uses only literal coordinate marks. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

def terminalFirstTests466 {a b c r k : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (s : Fin k → Fin r) :
    Matrix (Fin r ⊕ (Fin k × Fin b)) (Fin a × Fin b) (MvPolynomial σ ℂ) :=
  Matrix.of fun i p => match i with
    | .inl j => X (inc (j,.inl p.1)) * X (inc (j,.inr (.inl p.2)))
    | .inr (j,l) => if p.2=l then X (inc (s j,.inl p.1)) else 0

theorem terminal_first_tests_generic466 {a b c r k : ℕ} {F σ : Type*}
    (inc : Arm293 a b c r ↪ σ)
    (axes : Fin k ⊕ F ≃ Fin a)
    (label : (Fin k ⊕ (F × Fin b)) ↪ Fin r) :
    Generic (fun x : σ → ℂ =>
      ∀ z : Fin a × Fin b → ℂ,
        (∀ i, z ⬝ᵥ literalRadial302 (x ∘ inc) i=0) →
        (∀ j l, ∑ p : Fin a, (literalMarkOf294 (x ∘ inc)).x (label (.inl j)) p * z (p,l)=0) →
        z=0) := by
  classical
  let s := fun j : Fin k => label (.inl j)
  let Q := terminalFirstTests466 inc s
  have hEval (x : σ → ℂ) (z : Fin a × Fin b → ℂ) :
      (∀ i, z ⬝ᵥ literalRadial302 (x ∘ inc) i=0) →
      (∀ j l, ∑ p : Fin a, (literalMarkOf294 (x ∘ inc)).x (s j) p * z (p,l)=0) →
      (Q.map (eval x)) *ᵥ z=0 := by
    intro hrad hslice
    funext i
    rcases i with j | ⟨j,l⟩
    · simpa [Q,terminalFirstTests466,Matrix.mulVec,dotProduct,literalRadial302,literalMarkOf294,
        mul_comm] using hrad j
    · have h := hslice j l
      simp only [Q,terminalFirstTests466,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
        Matrix.map_apply,Matrix.of_apply,apply_ite (eval x),map_zero,eval_X,ite_mul,zero_mul]
      simp [literalMarkOf294,s] at h
      simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Pi.zero_apply,s] using h
  let lx : Fin k ⊕ (F × Fin b) → Fin a → ℂ :=
    Sum.elim (fun i => Pi.single (axes (.inl i)) 1)
      (fun p => Pi.single (axes (.inr p.1)) 1)
  let ly : Fin k ⊕ (F × Fin b) → Fin b → ℂ :=
    Sum.elim (fun _ => 0) (fun p => Pi.single p.2 1)
  let m : Mark293 a b c r := ⟨Function.extend label lx 0,Function.extend label ly 0,0⟩
  let x₀ := Function.extend inc (literalMarkPack294 m) 0
  have hMark : (literalMarkOf294 (x₀ ∘ inc))=m := by
    have hPack : x₀ ∘ inc=literalMarkPack294 m := by
      funext x
      exact Function.Injective.extend_apply inc.injective _ _ x
    rw [hPack,literalMarkOf_pack294]
  have hmx (i) : m.x (label i)=lx i := Function.Injective.extend_apply label.injective _ _ i
  have hmy (i) : m.y (label i)=ly i := Function.Injective.extend_apply label.injective _ _ i
  have hRow (z : Fin a × Fin b → ℂ) (j : Fin k) (l : Fin b) :
      ((Q.map (eval x₀)) *ᵥ z) (.inr (j,l))=z (axes (.inl j),l) := by
    have hx (p : Fin a) : x₀ (inc (s j,.inl p))= (Pi.single (axes (.inl j)) (1:ℂ) : Fin a → ℂ) p := by
      change (literalMarkOf294 (x₀ ∘ inc)).x (s j) p=_
      rw [hMark]
      exact congrFun (hmx (.inl j)) p
    simp only [Q,terminalFirstTests466,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      Matrix.map_apply,Matrix.of_apply,apply_ite (eval x₀),map_zero,eval_X,hx,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp [Pi.single_apply]
  have hRad (z : Fin a × Fin b → ℂ) (j : F) (l : Fin b) :
      ((Q.map (eval x₀)) *ᵥ z) (.inl (label (.inr (j,l))))=z (axes (.inr j),l) := by
    have hh : ((Q.map (eval x₀)) *ᵥ z) (.inl (label (.inr (j,l)))) =
        literalRadial302 (x₀ ∘ inc) (label (.inr (j,l))) ⬝ᵥ z := by
      simp [Q,terminalFirstTests466,Matrix.mulVec,dotProduct,literalRadial302,literalMarkOf294]
    rw [hh]
    unfold literalRadial302
    rw [hMark,hmx,hmy]
    simp [lx,ly,dotProduct,Fintype.sum_prod_type,Pi.single_apply,mul_ite,ite_mul]
  have hInj : ker (Q.map (eval x₀)).mulVecLin=⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    funext ⟨i,j⟩
    obtain ⟨i,rfl⟩ := axes.surjective i
    cases i with
    | inl i => exact (hRow z i j).symm.trans (congrFun hz _)
    | inr i => exact (hRad z i j).symm.trans (congrFun hz _)
  have hRank := (Q.map (eval x₀)).mulVecLin.finrank_range_add_finrank_ker
  rw [hInj,finrank_bot,add_zero] at hRank
  apply (fan_generic_poly_rank294 Q x₀).mono
  intro x hr z hrad hslice
  have hq := hEval x z hrad (by simpa [s] using hslice)
  have hk := (Q.map (eval x)).mulVecLin.finrank_range_add_finrank_ker
  change finrank ℂ (range (Q.map (eval x₀)).mulVecLin) ≤
    finrank ℂ (range (Q.map (eval x)).mulVecLin) at hr
  rw [hRank] at hr
  have hz : finrank ℂ (ker (Q.map (eval x)).mulVecLin)=0 := by omega
  have hz' := Submodule.finrank_eq_zero.mp hz
  have hmem : z∈ker (Q.map (eval x)).mulVecLin := LinearMap.mem_ker.mpr hq
  simpa [hz'] using hmem

#print axioms terminal_first_tests_generic466
end
end RectangularH3.FortyEight.SmallWide
