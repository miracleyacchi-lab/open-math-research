import HigherActualSlotHitJoins1703
import HigherActualOwnerNormalization1703
import HigherActualGaugedRawReference1703
import HigherActualRawGS1703

namespace RectangularH3.LowDeficit
open Module Matrix MvPolynomial RectangularH3.FiveCorePoles.Cotangent
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal

/-- Direct physical consumer of the nonzero fibre of the HIGHER §3
selected core. It extends this core, keeps the marked owner rows,
and constructs GS in the original affine variables. -/
theorem higher_actual_core_fibre_raw_GS1703
    {I J K : Type} [Fintype I] [DecidableEq I]
    {Z : Type} {n k B E a b r f : ℕ} (hn : 0 < n) {m : Fin n → ℕ}
    (F : I → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (own : Fin 3 → I)
    (core : Basis K ℂ (LinearMap.ker (higherRowSum F)))
    (hCore : ∀ j, ∃ (x : I → ℂ) (u : Fin B → ℂ), (core j).val = thirdPureRow x u)
    (hOnto : Function.Surjective (higherRowSum F))
    (base : (Σ s, Fin (m s)) → I → ℂ) (sy : (Σ s, Fin (m s)) → Fin k → ℂ)
    (scalar : Basis (Fin k ⊕ (Σ s, Fin (m s))) ℂ ((I ⊕ Fin n) → Fin k → ℂ))
    (mark : Fin k ↪ I) [Fintype J] [DecidableEq (Fin k ⊕ J)]
    (e : Fin k ⊕ J ≃ I ⊕ Fin n)
    (he : ∀ i, e (.inl i) = .inl (mark i))
    (hM : ∀ j, scalar (.inl j) =
      thirdPureRow (Pi.single (.inl (mark j)) 1) (Pi.single j 1))
    (hB : ∀ q : Σ s, Fin (m s), scalar (.inr q) =
      thirdPureRow (Pi.single (.inr q.1) 1 + Sum.elim (base q) (fun _ => 0)) (sy q))
    (slot : ∀ s, Fin (m s) × Fin 3 ↪ Fin B)
    (hF : Function.Surjective
      (of fun i t => F (own t.1) (Pi.single t.2 1) i : Matrix (Fin E) (Fin 3 × Fin B) ℂ).mulVec)
    (ex : Fin k ⊕ J ≃ Fin a) (ey : Fin k ⊕ Fin B ≃ Fin b)
    (hDim : r+E = a*b) (hEF : (a-1)+(b-1)+f = E)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 0 < k) (pa : Fin a) (pb : Fin b)
    (vars : ((Fin r × Fin a) ⊕ (Fin r × Fin b)) ↪ Z)
    (Q : MvPolynomial (Fin k × Fin E × Fin f) ℂ)
    (P : MvPolynomial (HigherCellAtom (Fin k) J (Fin B) E) ℂ)
    (hRead : ∀ z : HigherCellAtom (Fin k) J (Fin B) E → ℂ, eval z P ≠ 0 →
      ∃ N : Fin k → Matrix (Fin E) (Fin f) ℂ,
        eval (fun t => N t.1 t.2.1 t.2.2) Q ≠ 0 ∧
        ∀ i, LinearMap.range (N i).mulVecLin =
          LinearMap.ker (higherRetainedRows (fun x j => z (x,j)) i).mulVecLin)
    (g : Fin k → (Fin B → ℂ) ≃ₗ[ℂ] (Fin B → ℂ))
    (R : MvPolynomial (HigherScalarCell1600 (Fin k) J E) ℂ)
    (hR : R ≠ 0)
    (hFibre : ∀ s, eval s R = eval (fun (q,t) => match q with
      | .inl (i,j) => F (mark i) (g i (Pi.single j 1)) t
      | .inr v => s (v,t)) P) :
    let p := r+(a-1)+(b-1)
    let X v (i : Fin r) (j : Fin a) := v (vars (.inl (i,j)))
    let Y v (i : Fin r) (j : Fin b) := v (vars (.inr (i,j)))
    ∃ (mk : Fin k ↪ Fin r)
      (D : Matrix (Fin E) (Fin a × Fin b) ℂ)
      (er : Fin k → Fin p ⊕ Fin 2 ≃ MarkPairArm a b r)
      (ec : Fin k → Fin p ⊕ Fin f ≃ Fin a × Fin b)
      (GS : MvPolynomial Z ℂ), GS ≠ 0 ∧
        ∀ v : Z → ℂ, eval v GS ≠ 0 →
          (∀ i, X v i pa ≠ 0 ∧ Y v i pb ≠ 0) ∧
          finrank ℂ (radialSpan (X v) (Y v)) = r ∧
          (∀ i, finrank ℂ (LinearMap.range
            ((((radialSpan (X v) (Y v)).mkQ).comp (pairDLinear (X v i) (Y v i))).comp
              (rawPairZeroChart pa pb).subtype)) = (a-1)+(b-1)) ∧
          ∃ A : Fin k → Matrix (Fin p ⊕ Fin f) (Fin f) ℂ,
          (∀ i, LinearMap.range (A i).mulVecLin =
            LinearMap.ker ((rawPairNormalConstraint (X v) (Y v) (mk i)).submatrix
              (er i) (ec i)).mulVecLin) ∧
          eval (fun t => (D.submatrix _root_.id (ec t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  trace "A"
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨s,hs⟩ : ∃ s, eval s R ≠ 0 := by
    by_contra! h
    exact hR (MvPolynomial.funext fun s => (h s).trans (map_zero _).symm)
  let other : J ↪ I ⊕ Fin n := (⟨Sum.inr,Sum.inr_injective⟩ : J ↪ Fin k ⊕ J).trans e.toEmbedding
  have hSep (i : J) (j : Fin k) : other i ≠ .inl (mark j) := by
    rw [← he j]
    intro ht
    have hz : (Sum.inr i : Fin k ⊕ J) = Sum.inl j := e.injective ht
    cases hz
  trace "B"
  obtain ⟨G,C,hG,hHit,K',B',emb,hMarks,hPure⟩ :=
    higher_actual_slot_hit_joins1703 hn F own core hCore base sy scalar mark other hSep
      hM hB slot hF R s hs
  trace "C"
  have hGonto := higher_actual_joined_quotient_onto1552 F G C hG hOnto
  let marks : Fin k ↪ I ⊕ Fin n := mark.trans ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨hQonto,Bn,hMn,hPn⟩ := higher_actual_normalized_owner_basis1703 marks e he G C
    hGonto B' emb (fun j => Pi.single j 1) hMarks hPure
  trace "D"
  let scalarEval : HigherScalarCell1600 (Fin k) J E → ℂ := fun (q,t) =>
    match q with
    | .inl (i,j) => C (other i) (Pi.single j 1) t
    | .inr l => C (.inl (mark l.val.1)) (Pi.single l.val.2 1) t
  change eval scalarEval R ≠ 0 at hHit
  rw [hFibre] at hHit
  have hRawHit : eval (fun (q,t) => match q with
      | .inl (i,j) => (G ∘ e) (.inl i) (g i (Pi.single j 1)) t
      | .inr (.inl (i,j)) => (C ∘ e) (.inr i) (Pi.single j 1) t
      | .inr (.inr l) => (C ∘ e) (.inl l.val.1) (Pi.single l.val.2 1) t) P ≠ 0 := by
    apply ne_of_eq_of_ne _ hHit
    apply congrArg (fun f => eval f P)
    funext q
    rcases q with ⟨⟨i,j⟩ | (⟨i,j⟩ | l),t⟩
    · simp only [Function.comp_apply,he,hG]
    · rfl
    · simp only [Function.comp_apply,he,scalarEval]
  trace "E"
  obtain ⟨x,y,mk,D,Fr,hI,hK,hN⟩ := higher_actual_gauged_raw_reference1703
    ex ey (G ∘ e) (C ∘ e) hQonto Bn emb hMn hPn hDim hEF Q P hRead g hRawHit
  trace "F"
  have hd : r+(a-1)+(b-1)+f=a*b := by omega
  obtain ⟨er,ec,GS,hGS,hReadGS⟩ :=
    higher_actual_raw_GS1703 ha hb hd vars x y mk D Fr hI hK Q hN
  trace "G"
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨pr,pc,hPc⟩ := actual_reference_pivots_from_kernel_frame
    x y (mk i) (Fr i) (hI i) (hK i) hd
  obtain ⟨GD,hGD,hReadGD⟩ := actual_all_pair_dimensions_guard vars (mk i)
    pa pb x y pr pc hPc
  refine ⟨mk,D,er,ec,GS*GD,mul_ne_zero hGS hGD,?_⟩
  intro v hv
  rw [map_mul,mul_ne_zero_iff] at hv
  obtain ⟨hnz,hRad,hPair⟩ := hReadGD v hv.2
  exact ⟨hnz,hRad,hPair,hReadGS v hv.1⟩

#print axioms higher_actual_core_fibre_raw_GS1703
end RectangularH3.LowDeficit
