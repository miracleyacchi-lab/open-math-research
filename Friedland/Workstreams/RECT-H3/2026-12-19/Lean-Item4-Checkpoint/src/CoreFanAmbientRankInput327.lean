import CoreFanJointRational320
import CoreFanIntrinsicJointDenom326
import CoreFanActualJointSeed325

/-! Supply the real common denominator and seed regularity to the
intrinsic joint-rank theorem, keeping the same x/y/W chart. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap
noncomputable section
variable {G : Type} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k s h B : ℕ} {σ κ : Type}

def fanActualCore327 (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (w : Fin B ≃ Col149 n) (z : σ → ℂ) (i : Fin p) :
    Matrix (Out149 q) (Fin B) ℂ := fun d b => (W.map (eval z)) d (i,w b)

theorem fan_actual_intrinsic_denominator327 (D : Blocks149 n q R p)
    (P : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (W : Matrix (Out149 q) (PairIndex156 n p) (MultiP290 σ))
    (h0 : multiZero290 W = flatCore156 (seedCore156 D))
    (hL : ∀ i : Fin p, i.val < k → P i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1)
    (w : Fin B ≃ Col149 n) (incl : Fin h ↪ Fin p) (lam : ℂ) (mark : Fin k ↪ Fin p)
    (read : (Fin p × Col149 n × Out149 q → ℂ) →ₗ[ℂ] (κ → ℂ))
    (v₀ : JointPrivate325 mark s h B → ℂ) :
    ∃ den : MvPolynomial (σ ⊕ JointPrivate325 mark s h B) ℂ,
      ∃ num : κ ⊕ (ReserveNonmark192 mark s × Out149 q) →
          MvPolynomial (σ ⊕ JointPrivate325 mark s h B) ℂ,
        eval (Sum.elim 0 v₀) den ≠ 0 ∧
        ∀ z, eval z den ≠ 0 → ∀ i,
          fanSplitReadout324
            (fun x => read (fanPackGraph321 (actualGraph156 D P k (W.map (eval x)))))
            (fun x => fanScalarChart325 (s:=s) mark lam
              (fanActualCore327 W w x ∘ incl) (baseScalarRow197 (s:=s) (fanActualCore327 W w x))) z i =
          eval z (num i) / eval z den := by
  classical
  let e : JointVars320 mark s h B σ ≃ (σ ⊕ JointPrivate325 mark s h B) :=
    Equiv.sumCongr (Equiv.refl σ) (Equiv.prodAssoc _ _ _)
  obtain ⟨den,num,hDen,hNum⟩ := fan_joint_rational_readout320 D P W h0 w incl lam mark
  let den' := rename e den
  let num' := fun i => rename e (num i)
  let g := fun x => fanPackGraph321 (actualGraph156 D P k (W.map (eval x)))
  let S := fun x => fanScalarChart325 (s:=s) mark lam
    (fanActualCore327 W w x ∘ incl) (baseScalarRow197 (s:=s) (fanActualCore327 W w x))
  have he (z : σ ⊕ JointPrivate325 mark s h B → ℂ) (hz : eval z den' ≠ 0) :
      (∀ j, eval z (num' (.inr j)) / eval z den' = g (z ∘ Sum.inl) j) ∧
      (∀ i, eval z (num' (.inl i)) / eval z den' = S (z ∘ Sum.inl) (z ∘ Sum.inr) i) := by
    have hz' : eval (z ∘ e) den ≠ 0 := by simpa [den',eval_rename] using hz
    constructor
    · intro j
      simp only [num',den',eval_rename]
      have hze : (z ∘ e) ∘ (Sum.inl : σ → _) = z ∘ Sum.inl := rfl
      rw [← hze]
      exact (hNum (z ∘ e) hz').2 j
    · rintro ⟨a,d⟩
      simp only [num',den',eval_rename]
      rw [(hNum (z ∘ e) hz').1 a d,jointScalar_eval320]
      rfl
  obtain ⟨N,hN⟩ := fan_intrinsic_joint_numerator326 den' num' read g S he
  refine ⟨den',N,?_ ,hN⟩
  rw [show den' = rename e den from rfl,eval_rename,hDen]
  intro i hi
  have hw : W.map (eval ((Sum.elim 0 v₀ ∘ e) ∘ Sum.inl)) =
      flatCore156 (seedCore156 D) := h0
  rw [hw,hL i hi,Matrix.det_one]
  exact one_ne_zero

#print axioms fan_actual_intrinsic_denominator327
end
end RectangularH3.FortyEight.SmallWide
