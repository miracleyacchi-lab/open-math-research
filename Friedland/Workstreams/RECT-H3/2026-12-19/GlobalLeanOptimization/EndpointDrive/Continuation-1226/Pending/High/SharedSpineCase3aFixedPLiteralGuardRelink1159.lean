import SharedSpineActualCase3aHalfwidthQReferenceRelink1159
import SharedSpineCase3aRawRankCeiling
import SharedSpineActualSchubertReferencePivot
import SharedSpineActualSchubertGuardPolynomial
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap MvPolynomial

set_option maxHeartbeats 1000000 in
/-- The concrete fixed-P specialization supplies the Schubert guard consumed by
the existing same-point selector, over the original mark-coordinate ring. -/
theorem actual_case3a_fixedP_literal_guard [IsAlgClosed ℂ]
    {Z : Type} {a b c : ℕ} (hs : Strict a b c) (ha : 7 ≤ a)
    (hF : L a b + 10 ≤ deficit a b c) (hHalf : 2*(deficit a b c-b) ≤ b)
    (vars : ((Fin (expected a b c) × Fin a) ⊕ (Fin (expected a b c) × Fin b)) ↪ Z) :
    let r := expected a b c
    let n := a-2
    let f := deficit a b c-L a b
    let d := f+n
    let k := halfK b d n f
    let b₀ := b-k
    let p := r+(a-1)+(b-1)
    let X v (i : Fin r) (j : Fin a) := v (vars (.inl (i,j)))
    let Y v (i : Fin r) (j : Fin b) := v (vars (.inr (i,j)))
    ∀ Q : MvPolynomial (Fin k × (ReserveY b₀ k ⊕ Fin d) × Fin f) ℂ, Q ≠ 0 →
    ∃ (s : Fin k ↪ Fin r)
      (er : Fin k → Fin p ⊕ Fin 2 ≃ MarkPairArm a b r)
      (ec : Fin k → Fin p ⊕ Fin f ≃ Fin a × Fin b)
      (C : Matrix (ReserveY b₀ k ⊕ Fin d) (Fin a × Fin b) ℂ)
      (GS : MvPolynomial Z ℂ), GS ≠ 0 ∧
        ∀ v : Z → ℂ, eval v GS ≠ 0 →
          ∃ A : Fin k → Matrix (Fin p ⊕ Fin f) (Fin f) ℂ,
          (∀ i, LinearMap.range (A i).mulVecLin =
            LinearMap.ker ((rawPairNormalConstraint (X v) (Y v) (s i)).submatrix
              (er i) (ec i)).mulVecLin) ∧
          eval (fun t => (C.submatrix _root_.id (ec t.1) * A t.1) t.2.1 t.2.2) Q ≠ 0 := by
  classical
  dsimp only
  intro Q hQ
  obtain ⟨x,y,s,C,F,hI,hK,hQref⟩ :=
    actual_case3a_halfwidth_raw_schubert_reference hs ha hF hHalf Q hQ
  let r := expected a b c
  let f := deficit a b c-L a b
  let p := r+(a-1)+(b-1)
  have hb : a ≤ b := hs.ordered₁
  have hE : deficit a b c = a*b-r := rfl
  have hr : r ≤ a*b := by omega
  have hdim : p + f = a*b := by
    simp only [p,f,r] at hE hr ⊢
    have hL : L a b = (a-1)+(b-1) := by unfold L; omega
    omega
  choose pr pc hP using fun i => actual_reference_pivots_from_kernel_frame x y (s i)
    (F i) (hI i) (hK i) hdim
  let rowTail (i : _) := ↥((Set.range (pr i))ᶜ)
  let colTail (i : _) := ↥((Set.range (pc i))ᶜ)
  have hR i : Fintype.card (rowTail i) = Fintype.card (Fin 2) := by
    classical
    simp only [rowTail,Fintype.card_compl_set,Fintype.card_range,Fintype.card_sum,Fintype.card_fin]
    omega
  have hC i : Fintype.card (colTail i) = Fintype.card (Fin f) := by
    classical
    simp only [colTail,Fintype.card_compl_set,Fintype.card_range,Fintype.card_prod,Fintype.card_fin]
    omega
  let er i := (Equiv.sumCongr (Equiv.ofInjective (pr i) (pr i).injective)
    (Fintype.equivOfCardEq (hR i).symm)).trans (Equiv.Set.sumCompl _)
  let ec i := (Equiv.sumCongr (Equiv.ofInjective (pc i) (pc i).injective)
    (Fintype.equivOfCardEq (hC i).symm)).trans (Equiv.Set.sumCompl _)
  let target i := (F i).submatrix (ec i) _root_.id
  have hMul i (u : Fin f → ℂ) :
      (target i).mulVec u = (F i *ᵥ u) ∘ ec i := by
    ext j
    rfl
  have hTarget i : Function.Injective (target i).mulVec := by
    intro u v huv
    apply hI i
    rw [hMul,hMul] at huv
    exact (ec i).surjective.injective_comp_right huv
  let v₀ := Function.extend vars (Sum.elim (fun ij => x ij.1 ij.2) (fun ij => y ij.1 ij.2)) (fun _ => 0)
  let X (i : Fin r) (j : Fin a) : MvPolynomial Z ℂ := MvPolynomial.X (vars (.inl (i,j)))
  let Y (i : Fin r) (j : Fin b) : MvPolynomial Z ℂ := MvPolynomial.X (vars (.inr (i,j)))
  have hx : (fun i j => eval v₀ (X i j)) = x := by
    funext i j
    rw [show eval v₀ (X i j) = v₀ (vars (.inl (i,j))) by exact MvPolynomial.eval_X _]
    exact Function.Injective.extend_apply vars.injective _ _ _
  have hy : (fun i j => eval v₀ (Y i j)) = y := by
    funext i j
    rw [show eval v₀ (Y i j) = v₀ (vars (.inr (i,j))) by exact MvPolynomial.eval_X _]
    exact Function.Injective.extend_apply vars.injective _ _ _
  have hKT i : LinearMap.range (target i).mulVecLin =
        LinearMap.ker ((rawPairNormalConstraint x y (s i)).submatrix (er i) (ec i)).mulVecLin := by
    ext w
    change (∃ u, (target i).mulVec u = w) ↔
      (rawPairNormalConstraint x y (s i)).submatrix (er i) (ec i) *ᵥ w = 0
    rw [Matrix.submatrix_mulVec_equiv]
    constructor
    · rintro ⟨u,hu⟩
      have hzero := (show (F i).mulVecLin u ∈ LinearMap.ker
        (rawPairNormalConstraint x y (s i)).mulVecLin from (hK i) ▸ ⟨u,rfl⟩)
      rw [← hu,hMul]
      simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using
        (show ((rawPairNormalConstraint x y (s i)) *ᵥ (F i *ᵥ u)) ∘ er i = 0 from
          congrArg (fun q => q ∘ er i) (LinearMap.mem_ker.mp hzero))
    · intro hw
      have zz : (rawPairNormalConstraint x y (s i)) *ᵥ (w ∘ (ec i).symm) = 0 :=
        (er i).surjective.injective_comp_right (by simpa using hw)
      obtain ⟨u,hu⟩ := (hK i).symm ▸ (LinearMap.mem_ker.mpr zz)
      change F i *ᵥ u = w ∘ (ec i).symm at hu
      exact ⟨u,by rw [hMul]; simpa only [Function.comp_assoc,Equiv.symm_comp_self,
        Function.comp_id] using congrArg (fun q => q ∘ ec i) hu⟩
  have hProd i : C.submatrix _root_.id (ec i) * target i = C * F i :=
    (Matrix.submatrix_mul_equiv C (F i) _root_.id (ec i) _root_.id).trans rfl
  have hgProd : eval (fun t => (C.submatrix _root_.id (ec t.1) * target t.1) t.2.1 t.2.2) Q ≠ 0 := by
    simp_rw [hProd]
    exact hQref
  obtain ⟨GS,hg,hh⟩ := actual_schubert_guard_of_physical_raw_reference
    X Y s er ec C 1 v₀ (by simp)
    (fun v i _ => by
      rw [Fintype.card_fin]
      exact case3a_raw_rank_ceiling (a := a) (b := b) (by omega) (by omega) _ _ (s i))
    (by rw [hx,hy]; exact hP) target hTarget (by rw [hx,hy]; exact hKT) Q hgProd
  refine ⟨s,er,ec,C,GS,hg,?_⟩
  intro v hv
  simpa only [X,Y,MvPolynomial.eval_X] using (hh v hv).2

#print axioms actual_case3a_fixedP_literal_guard
end RectangularH3.SharedSpine.Literal
