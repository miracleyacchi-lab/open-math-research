import FourierActual129
import FourierMinorOpen129

/-! The genuine local full-column tests suffice for the unrestricted
coded-arm genericity result. Witness fabrication is a separate theorem. -/

namespace RectangularH3.FortyEight.Mixed.Fourier129
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

variable {r a b c : ℕ} {ι : Type*} [DecidableEq ι]
variable (owner : Fin r → ι) (slice : Fin c → ι)
abbrev LocalBatchColV (s : ι) (d : Labels owner s → Fin b) :=
  (Slices slice s × Fin r) ⊕ (Σ t : Labels owner s, {j : Fin b // j ≠ d t})

abbrev BatchColV (s : ι) (d : Fin r → Fin b) :=
  LocalBatchColV owner slice s (fun t => d t.val)

def batchVelocityV {s : ι} {d : Labels owner s → Fin b} :
    LocalBatchColV owner slice s d → Velocity r a b c
  | .inl (k,i) => (i,.inr (.inr k.val))
  | .inr ⟨i,j⟩ => (i.val,.inr (.inl j.val))

def localLiteralBatchV (s : ι) (d : Labels owner s → Fin b) :
    Matrix (BatchRow slice a b s) (LocalBatchColV owner slice s d) (Poly r a b c) :=
  (rawJac r a b c).submatrix (fun p => (p.1,p.2.1,p.2.2.val))
    (batchVelocityV owner slice)

abbrev literalBatchV (s : ι) (d : Fin r → Fin b) :=
  localLiteralBatchV (a:=a) (c:=c) owner slice s (fun t => d t.val)

def batchCoeffV {s : ι} {d : Fin r → Fin b} (w : Labels owner s → Fin b → ℂ)
    (ρ : Slices slice s → Fin r → ℂ) : BatchColV owner slice s d → ℂ
  | .inl (k,i) => -ρ k i
  | .inr ⟨i,j⟩ => w i j.val

theorem raw_mulvecV (z : Raw r a b c) (s : ι) (d : Fin r → Fin b)
    (w : Labels owner s → Fin b → ℂ) (ρ : Slices slice s → Fin r → ℂ)
    (hzero : ∀ t, w t (d t.val) = 0)
    (i : Fin a) (j : Fin b) (k : Slices slice s) :
    ((literalBatchV owner slice s d).map (eval z)).mulVec
      (batchCoeffV owner slice w ρ) (i,j,k) =
    (∑ t : Labels owner s, z (.inr (t.val,k.val)) • pureSecondMap z t.val (w t)) j i -
      (∑ t : Fin r, ρ k t • radial (xAt z t) (yAt z t)) j i := by
  classical
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type, Fintype.sum_sigma,
    Matrix.map_apply,literalBatchV,localLiteralBatchV,submatrix_apply,batchVelocityV,batchCoeffV,
    rawJac,eval_X,map_mul,map_zero,apply_ite,ite_mul,zero_mul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pureSecondMap,LinearMap.coe_mk,
    AddHom.coe_mk,radial]
  have hr : (∑ h : Slices slice s, ∑ t : Fin r,
      if h.val = k.val then xAt z t i * yAt z t j * (-ρ h t) else 0) =
      -(∑ t : Fin r, ρ k t * (yAt z t j * xAt z t i)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have htest (h : Slices slice s) : h.val = k.val ↔ h = k := Subtype.ext_iff.symm
    simp only [htest]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    ring
  have hu (t : Labels owner s) :
      (∑ l : {l : Fin b // l ≠ d t.val}, if l.val = j then
        xAt z t.val i * z (.inr (t.val,k.val)) * w t l.val else 0) =
        z (.inr (t.val,k.val)) * (w t j * xAt z t.val i) := by
    let f (l : Fin b) := if l = j then xAt z t.val i * z (.inr (t.val,k.val)) * w t l else 0
    have hf : (∑ l : {l : Fin b // l ≠ d t.val}, f l.val) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin b => l ≠ d t.val), f l :=
      (Finset.sum_subtype (p := fun l : Fin b => l ≠ d t.val) _ (fun l => by simp) f).symm
    change (∑ l : {l : Fin b // l ≠ d t.val}, f l.val) = _
    rw [hf,Finset.sum_eq_single j]
    · dsimp only [f]
      rw [if_pos rfl]
      ring
    · intro l _ hlj
      simp [f,hlj]
    · intro ha
      have hj : j = d t.val := by simpa using ha
      simp [f,hj,hzero t]
  change (∑ h : Slices slice s, ∑ t : Fin r,
      if h.val = k.val then xAt z t i * yAt z t j * (-ρ h t) else 0) +
    (∑ t : Labels owner s, ∑ l : {l : Fin b // l ≠ d t.val},
        if l.val = j then xAt z t.val i * z (.inr (t.val,k.val)) * w t l.val else 0) = _
  rw [hr]
  simp_rw [hu]
  abel

variable (d : Fin r → Fin b)

theorem supported_literal_mulVec (s : ι) (z : Raw r a b c) :
    ((literalBatchV owner slice s d).map
        (restrictPoly owner slice)).map (eval z) =
      (literalBatchV owner slice s d).map (eval (supported owner slice z)) := by
  ext i j
  simp only [Matrix.map_apply, eval_restrictPoly]

/-- Local full-column rank of the genuine supported submatrices
produces one full-column rank augmented matrix in the original marks. -/
theorem full_augmented_of_local_supported (z : Raw r a b c)
    (hoff : ∀ t k, owner t ≠ slice k → z (.inr (t,k)) = 0)
    (h : ∀ s, Function.Injective ((literalBatchV owner slice s d).map (eval z)).mulVec) :
    LinearIndependent ℂ (augmentedColumn z d) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  let ρ (k : Fin c) (t : Fin r) : ℂ := - f (.inl (k,t))
  let w (t : Fin r) (j : Fin b) : ℂ :=
    if hj : j ≠ d t then f (.inr ⟨t,⟨j,hj⟩⟩) else 0
  have hw (t : Fin r) : w t (d t) = 0 := by simp [w]
  have hglob (k : Fin c) :
      (∑ t, z (.inr (t,k)) • pureSecondMap z t (w t)) =
        ∑ t, ρ k t • radial (xAt z t) (yAt z t) := by
    have hk := congrFun hf k
    let v (t : Fin r) (j : FreeAxes d t) : ℂ :=
      f (.inr ⟨t,j⟩)
    have heq : f = Sum.elim (fun p : Fin c × Fin r => -ρ p.1 p.2)
        (fun p => v p.1 p.2) := by
      funext x
      cases x <;> simp [ρ, v]
    rw [heq, augmented_eval z d (fun k t => -ρ k t) v k] at hk
    have hv (t : Fin r) : (∑ j, v t j • basisSecond j.val) = w t := by
      funext j
      by_cases hj : j = d t
      · rw [hj]
        simp only [hw, Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_eq_zero (fun j _ => by simp [basisSecond, j.property])
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single_of_mem ⟨j,hj⟩ (Finset.mem_univ _)]
        · simp [basisSecond, w, hj, v]
        · intro k _ hne
          have hval : k.val ≠ j := fun e => hne (Subtype.ext e)
          simp [basisSecond, hval]
    simp_rw [← map_smul, ← map_sum, hv, neg_smul, Finset.sum_neg_distrib] at hk
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hk)
  have hb (s : ι) :
      (batchCoeffV (d := d) owner slice (fun (t : Labels owner s) => w t.val)
        (fun (k : Slices slice s) => ρ k.val)) = 0 := by
    apply h s
    rw [mulVec_zero]
    funext row
    rcases row with ⟨i,j,k⟩
    rw [raw_mulvecV owner slice z s d _ _ (fun t => hw t.val)]
    have hh : (∑ t : Labels owner s, z (.inr (t.val,k.val)) •
       pureSecondMap z t.val (w t.val)) =
        ∑ t : Fin r, z (.inr (t,k.val)) • pureSecondMap z t (w t) := by
      calc
        _ = ∑ t ∈ Finset.univ.filter (fun t : Fin r => owner t = s),
            z (.inr (t,k.val)) • pureSecondMap z t (w t) :=
          (Finset.sum_subtype (p := fun t : Fin r => owner t = s) _
            (fun _ => by simp) _).symm
        _ = _ := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro t _
          by_cases ht : owner t = s
          · simp [ht]
          · have hk : owner t ≠ slice k.val := fun e => ht (e.trans k.property)
            simp [ht, hoff t k.val hk]
    rw [hh, hglob, sub_self]
    rfl
  intro x
  rcases x with ⟨k,t⟩ | ⟨t,j⟩
  · have h0 := congrFun (hb (slice k)) (.inl (⟨k,rfl⟩,t))
    simpa [batchCoeffV, ρ] using h0
  · have h0 := congrFun (hb (owner t)) (.inr ⟨⟨t,rfl⟩,j⟩)
    simpa [batchCoeffV, w, j.property] using h0

/-- No explicit minor row selection is required in this interface.
Local actual full-column witnesses remain the only geometric premises. -/
theorem generic_coded_of_local_supported [Fintype ι]
    (h : ∀ s, ∃ z : Raw r a b c,
      Function.Injective
        ((literalBatchV owner slice s d).map (eval (supported owner slice z))).mulVec) :
    Contact.Generic (fun z : Raw r a b c => Function.Injective (codedSecond z)) := by
  apply generic_of_one_augmented_witness d
  have hgen (s : ι) : Contact.Generic (fun z : Raw r a b c =>
      Function.Injective
        ((literalBatchV owner slice s d).map (eval (supported owner slice z))).mulVec) := by
    simp_rw [← supported_literal_mulVec owner slice d]
    apply Contact.generic_injective
    simpa only [supported_literal_mulVec] using h s
  obtain ⟨z, hz⟩ := (Contact.generic_forall hgen).nonempty
  exact ⟨supported owner slice z,
    full_augmented_of_local_supported owner slice d _ (supported_off owner slice z) hz⟩

def localBatchGoodV (s : ι) (z : Raw r a b c) (p : Labels owner s → Fin b) : Prop :=
  Function.Injective ((localLiteralBatchV owner slice s p).map (eval z)).mulVec

/-- Only the labels active in the tested batch affect its pivot map. -/
theorem batch_rank_change_inactive_pivots {d' : Fin r → Fin b} (s : ι)
    (hp : ∀ t : Labels owner s, d t.val = d' t.val) (z : Raw r a b c)
    (h : Function.Injective ((literalBatchV owner slice s d').map (eval z)).mulVec) :
    Function.Injective ((literalBatchV owner slice s d).map (eval z)).mulVec := by
  have he : (fun t : Labels owner s => d t.val) = (fun t => d' t.val) := funext hp
  have hh : localBatchGoodV owner slice s z (fun t => d' t.val) := h
  exact (congrArg (localBatchGoodV owner slice s z) he).mpr hh

/-- Each local geometry proof may choose its own pivot coordinates.
The global family uses only the pivot choice of each label's unique owner batch. -/
theorem generic_coded_of_individual_supported [Fintype ι]
    (h : ∀ s, ∃ p : Fin r → Fin b, ∃ z : Raw r a b c,
      Function.Injective
        ((literalBatchV owner slice s p).map (eval (supported owner slice z))).mulVec) :
    Contact.Generic (fun z : Raw r a b c => Function.Injective (codedSecond z)) := by
  classical
  choose p z h using h
  let pivot (t : Fin r) := p (owner t) t
  apply generic_coded_of_local_supported owner slice pivot
  intro s
  refine ⟨z s, batch_rank_change_inactive_pivots owner slice pivot s ?_ _ (h s)⟩
  intro t
  exact congrFun (congrArg p t.property) t.val

#print axioms generic_coded_of_individual_supported
#print axioms full_augmented_of_local_supported
#print axioms generic_coded_of_local_supported
end
end RectangularH3.FortyEight.Mixed.Fourier129
