import SixOneActualLimitCauchy
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators Matrix
noncomputable section
variable {A B C D : Type*} {L K : A → Type*} {J : D → Type*}

theorem actualReceiverCauchyMinor_det
    [DecidableEq A] [DecidableEq B] [Fintype D] [DecidableEq D] [∀ d,Fintype (J d)]
    {I H T : Type*} [Fintype I] [DecidableEq I] [Fintype H]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (g : A) (evalLabel : I → D)
    (axis : I ⊕ I → K g) (lab : H → Sigma L) (selected : I → H)
    (eJ : (i : I) → Option (J (evalLabel i)) ≃ H)
    (hw : H → ℂ) (scale : I → ℂ)
    (howner : ∀ i, owner (evalLabel i) = lab (selected i))
    (hskip : ∀ i, eJ i none = selected i)
    (hnb : ∀ i j, nb (evalLabel i) j = lab (eJ i (some j)))
    (hweights : ∀ i j, (if same ⟨evalLabel i,j⟩ then w (evalLabel i) j else 0) =
      scale i * hw (eJ i (some j)))
    (hscale : ∀ i, scale i ≠ 0)
    (frame : (k : K g) → ((C → ℂ) ⧸ SixOneThirdRemoved.removed
       (fun r : Sigma K => R r.1) z ⟨g,k⟩) →ₗ[ℂ] (T → ℂ))
    (t : T)
    (hz : ∀ i k, frame k ((SixOneThirdRemoved.removed
      (fun r : Sigma K => R r.1) z ⟨g,k⟩).mkQ (z (owner (evalLabel i)))) t = 1)
    (hC : (d1ClusterMinor selected
        (fun i h => hw h / (shift (lab h) - shift (lab (selected i))))
        (fun h => vel (lab h) g) (fun h c => Q g (y (lab h)) (axis c))).det ≠ 0) :
    (Matrix.of fun (row col : I ⊕ I) => frame (axis col)
      (actualThirdQ R z (row.elim
        (fun i => (actualSixOneO Q y z).col (Sum.inl (owner (evalLabel i),g)))
        (fun i => ((actualLimitBC Q y z owner nb shift vel same) * literalKernelWeights w).col
          (evalLabel i))) ⟨g,axis col⟩) t).det ≠ 0 := by
  classical
  let s : I ⊕ I → ℂ := Sum.elim (fun _ => 1) scale
  let M := d1ClusterMinor selected
        (fun i h => hw h / (shift (lab h) - shift (lab (selected i))))
        (fun h => vel (lab h) g) (fun h c => Q g (y (lab h)) (axis c))
  have he : (Matrix.of fun (row col : I ⊕ I) => frame (axis col)
      (actualThirdQ R z (row.elim
        (fun i => (actualSixOneO Q y z).col (Sum.inl (owner (evalLabel i),g)))
        (fun i => ((actualLimitBC Q y z owner nb shift vel same) * literalKernelWeights w).col
          (evalLabel i))) ⟨g,axis col⟩) t) = Matrix.diagonal s * M := by
    ext row col
    rw [Matrix.diagonal_mul]
    rcases row with i|i
    · change frame (axis col)
        (actualThirdQ R z ((actualSixOneO Q y z).col (Sum.inl (owner (evalLabel i),g))) ⟨g,axis col⟩) t =
        1 * Q g (y (lab (selected i))) (axis col)
      rw [actualLimitOrdinaryA_third_row,if_pos rfl,map_smul,Pi.smul_apply,smul_eq_mul,hz,one_mul,mul_one,howner]
    · change frame (axis col)
        (actualThirdQ R z (((actualLimitBC Q y z owner nb shift vel same) * literalKernelWeights w).col
          (evalLabel i)) ⟨g,axis col⟩) t = scale i * M (Sum.inr i) col
      rw [actualLimitBC_third_row,map_smul,Pi.smul_apply,smul_eq_mul,hz,mul_one]
      exact limitMiddle_eq_original_d1 Q y owner nb shift vel same w g evalLabel axis lab
        selected eJ hw scale howner hskip hnb hweights i col
  rw [he,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => by
    cases j with
    | inl i => exact one_ne_zero
    | inr i => exact hscale i) hC

def actualActiveReceiverBank
    [DecidableEq A] [DecidableEq B] [Fintype D] [DecidableEq D] [∀ d,Fintype (J d)]
    {T G : Type*} {I : G → Type*}
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (g : A) (ev : (p : G) → I p → D)
    (frame : (k : K g) → ((C → ℂ) ⧸ SixOneThirdRemoved.removed
       (fun r : Sigma K => R r.1) z ⟨g,k⟩) →ₗ[ℂ] (T → ℂ)) :
    Matrix (K g × T) (Sigma (fun p => I p ⊕ I p)) ℂ :=
  fun r col => frame r.1 (actualThirdQ R z (col.2.elim
    (fun i => (actualSixOneO Q y z).col (Sum.inl (owner (ev col.1 i),g)))
    (fun i => ((actualLimitBC Q y z owner nb shift vel same) * literalKernelWeights w).col
      (ev col.1 i))) ⟨g,r.1⟩) r.2

theorem actualActiveReceiverBank_injective
    [DecidableEq A] [DecidableEq B] [Fintype D] [DecidableEq D] [∀ d,Fintype (J d)]
    {T G : Type*} [Fintype G] [DecidableEq G] {I : G → Type*}
    [∀ p,Fintype (I p)] [∀ p,DecidableEq (I p)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (g : A) (ev : (p : G) → I p → D)
    (frame : (k : K g) → ((C → ℂ) ⧸ SixOneThirdRemoved.removed
       (fun r : Sigma K => R r.1) z ⟨g,k⟩) →ₗ[ℂ] (T → ℂ))
    (third : G → T) (middle : (p : G) → I p ⊕ I p → K g)
    (hz : ∀ p q i k, p ≠ q → frame k ((SixOneThirdRemoved.removed
      (fun r : Sigma K => R r.1) z ⟨g,k⟩).mkQ (z (owner (ev q i)))) (third p) = 0)
    (hminor : ∀ p, (Matrix.of fun row col : I p ⊕ I p =>
      actualActiveReceiverBank Q y z R owner nb shift vel same w g ev frame
        (middle p col,third p) ⟨p,row⟩).det ≠ 0) :
    Function.Injective (actualActiveReceiverBank Q y z R owner nb shift vel same w g ev frame).mulVec := by
  let M := actualActiveReceiverBank Q y z R owner nb shift vel same w g ev frame
  let read : Sigma (fun p => I p ⊕ I p) → K g × T :=
    fun p => (middle p.1 p.2,third p.1)
  let block : (p : G) → Matrix (I p ⊕ I p) (I p ⊕ I p) ℂ :=
    fun p i j => M (read ⟨p,i⟩) ⟨p,j⟩
  have hzero : ∀ p q (i : I p ⊕ I p) (j : I q ⊕ I q), p ≠ q →
      M (read ⟨p,i⟩) ⟨q,j⟩ = 0 := by
    intro p q i j hpq
    rcases j with j|j
    · change frame (middle p i) (actualThirdQ R z
        ((actualSixOneO Q y z).col (Sum.inl (owner (ev q j),g))) ⟨g,middle p i⟩) (third p) = 0
      rw [actualLimitOrdinaryA_third_row,if_pos rfl,map_smul,Pi.smul_apply,smul_eq_mul,hz p q j (middle p i) hpq,mul_zero]
    · change frame (middle p i) (actualThirdQ R z
        (((actualLimitBC Q y z owner nb shift vel same) * literalKernelWeights w).col
          (ev q j)) ⟨g,middle p i⟩) (third p) = 0
      rw [actualLimitBC_third_row,map_smul,Pi.smul_apply,smul_eq_mul,hz p q j (middle p i) hpq,mul_zero]
  have hlocal (p : G) : Function.Injective (block p).mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have he : block p = (Matrix.of fun row col : I p ⊕ I p =>
      M (read ⟨p,col⟩) ⟨p,row⟩).transpose := rfl
    rw [he,Matrix.det_transpose]
    exact (hminor p).isUnit
  intro x y' hx
  funext ⟨p,i⟩
  apply congrFun (hlocal p ?_) i
  funext j
  have hcalc (v : (Sigma (fun p => I p ⊕ I p)) → ℂ) :
      M.mulVec v (read ⟨p,j⟩) = (block p).mulVec (fun k => v ⟨p,k⟩) j := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sigma]
    refine Finset.sum_eq_single p ?_ ?_
    · intro q _ hq
      exact Finset.sum_eq_zero (fun k _ => by rw [hzero p q j k (Ne.symm hq),zero_mul])
    · simp
  exact (hcalc x).symm.trans ((congrFun hx (read ⟨p,j⟩)).trans (hcalc y'))

theorem actualActiveReceiverBank_rank
    [DecidableEq A] [DecidableEq B] [Fintype D] [DecidableEq D] [∀ d,Fintype (J d)]
    {T G : Type*} [Fintype G] {I : G → Type*} [∀ p,Fintype (I p)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ) (R : A → Set (Sigma L))
    (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (shift : Sigma L → ℂ) (vel : Sigma L → A → ℂ) (same : Sigma J → Bool)
    (w : (d : D) → J d → ℂ) (g : A) (ev : (p : G) → I p → D)
    (frame : (k : K g) → ((C → ℂ) ⧸ SixOneThirdRemoved.removed
       (fun r : Sigma K => R r.1) z ⟨g,k⟩) →ₗ[ℂ] (T → ℂ))
    (h : Function.Injective (actualActiveReceiverBank Q y z R owner nb shift vel same w g ev frame).mulVec) :
    Module.finrank ℂ (LinearMap.range
      (actualActiveReceiverBank Q y z R owner nb shift vel same w g ev frame).mulVecLin) =
      ∑ p : G, 2 * Fintype.card (I p) := by
  let M := actualActiveReceiverBank Q y z R owner nb shift vel same w g ev frame
  have he := (LinearEquiv.ofInjective M.mulVecLin h).finrank_eq
  rw [← he, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun p _ => by rw [Fintype.card_sum,two_mul]
end
end RectangularH3.FirstAxes.SixOne
