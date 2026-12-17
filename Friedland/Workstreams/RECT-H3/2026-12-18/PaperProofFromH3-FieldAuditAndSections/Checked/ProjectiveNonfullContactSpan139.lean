import ProjectiveActualContactDerivative139
import ProjectiveCoordinateNonfull139

/-! Exact nonfull actual contact in the ambient pair coordinates.
The explicit radial span is retained on both sides; its quotient is
the projective assertion S=P^⊥. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem eval_support_product139
    (f : Matrix ((A × B) × C) Unit K) (w : A × B → K) (e : C → K) :
    tensorEval139 f w e = w ⬝ᵥ ((conormalMatrix139 f) *ᵥ e) := by
  classical
  simp only [tensorEval139,dotProduct,Fintype.sum_prod_type,Matrix.col,Matrix.transpose_apply,
    conormalMatrix139,Matrix.of_apply,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

def pairSupportPerp139 (f : Matrix ((A × B) × C) Unit K) :
    Submodule K (A × B → K) where
  carrier := {w | ∀ e : C → K, w ⬝ᵥ ((conormalMatrix139 f) *ᵥ e) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy e
    rw [add_dotProduct,hx e,hy e,add_zero]
  smul_mem' := by
    intro a x hx e
    rw [smul_dotProduct, hx e,smul_zero]

def actualPairContact139 (x : A → K) (y : B → K) (z : C → K)
    (f : Matrix ((A × B) × C) Unit K) : Set (A × B → K) :=
  {w | ∃ ua : A → K, ∃ ub : B → K,
      w = pairTangent139 x y ua ub ∧ (∀ e, tensorEval139 f w e = 0) ∧
      ∀ ηa : A → K, ∀ ηb : B → K,
        (∀ e, tensorEval139 f (pairTangent139 x y ηa ηb) e = 0) →
        tensorEval139 f (fun p => ηa p.1 * ub p.2 + ua p.1 * ηb p.2) z = 0}

def actualPairContactSum139 (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K) : Submodule K (A × B → K) :=
  Submodule.span K (⋃ i, actualPairContact139 (x i) (y i) (z i) f)

def actualRadialSpan139 (x : I → A → K) (y : I → B → K) : Submodule K (A × B → K) :=
  Submodule.span K (Set.range fun i => fun p : A × B => x i p.1*y i p.2)

omit [Infinite K] [Fintype I] [DecidableEq I] in
private theorem literal_radial_annihilates139 (x : I → A → K) (y : I → B → K)
    (z : I → C → K) (f : Matrix ((A × B) × C) Unit K)
    (hf : actualJacobian139 x y z * f = 0) (i : I) :
    (fun p : A × B => x i p.1*y i p.2) ∈ pairSupportPerp139 f := by
  classical
  intro e
  have hEntry (c : C) : ∑ p : A × B, (x i p.1*y i p.2)*f (p,c) () = 0 := by
    have hz := congrFun (congrFun hf (i, Sum.inr (Sum.inr c))) ()
    simp only [Matrix.mul_apply, actualJacobian139, Matrix.of_apply,
      Matrix.zero_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hz ⊢
    exact hz
  change (fun p : A × B => x i p.1*y i p.2) ⬝ᵥ
      ((conormalMatrix139 f) *ᵥ e) = 0
  simp only [dotProduct, Matrix.mulVec, conormalMatrix139, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hh : (∑ p : A × B, x i p.1*y i p.2*(f (p,j) ()*e j)) =
      (∑ p : A × B, x i p.1*y i p.2*f (p,j) ())*e j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hh,hEntry,zero_mul]

theorem actual_nonfull_contact_span139
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K)
    (hf : actualJacobian139 x y z * f = 0)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K), (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hSupp : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K) (g : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z' * g = 0 →
      (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (hp : (conormalMatrix139 f).rank < Fintype.card C) :
    actualPairContactSum139 x y z f ⊔ actualRadialSpan139 x y = pairSupportPerp139 f := by
  classical
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      intro p hp'
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp'
      obtain ⟨ua,ub,_,hB,_⟩ := hi
      intro e
      rw [← eval_support_product139]
      exact hB e
    · apply Submodule.span_le.mpr
      rintro p ⟨i,rfl⟩
      exact literal_radial_annihilates139 x y z f hf i
  · intro w hw
    let T := (conormalMatrix139 f).mulVecLin
    have hneq : LinearMap.ker T ≠ ⊥ := by
      intro hbot
      have hn := T.finrank_range_add_finrank_ker
      change (conormalMatrix139 f).rank + finrank K (LinearMap.ker T) =
        finrank K (C → K) at hn
      rw [hbot,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card] at hn
      exact (Nat.ne_of_lt hp) hn
    obtain ⟨e,he,he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneq
    have he' : conormalMatrix139 f *ᵥ e = 0 := LinearMap.mem_ker.mp he
    have hec : ∃ c, e c ≠ 0 := by
      by_contra! hc
      exact he0 (funext hc)
    obtain ⟨c,hc⟩ := hec
    obtain ⟨u,hu⟩ := coordinate_nonfull_lift139 (actualJacobian139 x y z) f hf
      (fun g hg => hSupp x y z g rfl hg) w e he' hw
    let t : I → A × B → K := fun i =>
      pairTangent139 (x i) (y i) (fun j => u (i,.inl j)) (fun j => u (i,.inr (.inl j)))
    have hContact := actual_moving_pair_contact139 x y z f hf hRank hSupp w e u he' hw hu
    have hT (i : I) : t i ∈ actualPairContactSum139 x y z f := by
      apply Submodule.subset_span
      apply Set.mem_iUnion.mpr
      exact ⟨i, (fun j => u (i,.inl j)), (fun j => u (i,.inr (.inl j))), rfl,
        hContact.1 i, hContact.2 i⟩
    let R : I → A × B → K := fun i p => x i p.1*y i p.2
    have hR (i : I) : R i ∈ actualRadialSpan139 x y := Submodule.subset_span ⟨i,rfl⟩
    have hEq : e c • w = (∑ i, z i c • t i) + ∑ i, u (i,.inr (.inr c)) • R i := by
      funext p
      have h := congrFun hu (p,c)
      rw [actualJacobianOut139] at h
      simp only [t, R, pairTangent139, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      calc
        e c * w p = w p * e c := mul_comm _ _
        _ = _ := by
          rw [← h]
          apply Finset.sum_congr rfl
          intro i _
          ring
    have hsum₁ : (∑ i, z i c • t i) ∈ actualPairContactSum139 x y z f :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hT i))
    have hsum₂ : (∑ i, u (i,.inr (.inr c)) • R i) ∈ actualRadialSpan139 x y :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hR i))
    have hew : e c • w ∈ actualPairContactSum139 x y z f ⊔ actualRadialSpan139 x y := by
      rw [hEq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hsum₁) (Submodule.mem_sup_right hsum₂)
    have hmul := Submodule.smul_mem (actualPairContactSum139 x y z f ⊔ actualRadialSpan139 x y) (e c)⁻¹ hew
    rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at hmul

omit [Infinite K] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem projectivize_contact_span139 (S P R : Submodule K (A × B → K))
    (h : S ⊔ R = P) : S.map R.mkQ = P.map R.mkQ := by
  have hbot : R.map R.mkQ = ⊥ := by
    apply bot_unique
    rintro y ⟨v,hv,rfl⟩
    rw [Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hv
  rw [← h, Submodule.map_sup, hbot, sup_bot_eq]

#print axioms actual_nonfull_contact_span139
#print axioms projectivize_contact_span139
end
end RectangularH3.Projective
