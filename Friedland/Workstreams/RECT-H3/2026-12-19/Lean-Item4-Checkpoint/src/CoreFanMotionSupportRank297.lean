import CoreFanMotionSupport296
import CoreFanMotionRowRange294

/-! Compute the fixed-pair physical support rank in the same labelled
coordinates as the actual Gale motion, not from a dimension surrogate. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module
noncomputable section
variable {K H R V : Type*} [Field K] [Infinite K] {C : R → Type*}
  [Fintype H] [Fintype R] [Fintype V] [∀ i, Fintype (C i)]

omit [Infinite K] [Fintype H] [Fintype R] [Fintype V] in
theorem actual_contact_fibre_rank297
    (B : (i : R) → C i → V → K) (P Kpair : Submodule K (V → K)) (i : R)
    (hB : Function.Injective (pairFrame133 B i))
    (hK : LinearMap.range (pairFrame133 B i)=Kpair) :
    finrank K (P.comap (pairFrame133 B i))=finrank K ↥(P ⊓ Kpair) := by
  let F := (pairFrame133 B i).domRestrict (P.comap (pairFrame133 B i))
  have hF : Function.Injective F := fun _ _ h => Subtype.ext (hB h)
  have hr : LinearMap.range F=P ⊓ Kpair := by
    rw [show F=(pairFrame133 B i).domRestrict (P.comap (pairFrame133 B i)) by rfl,
      LinearMap.range_domRestrict,Submodule.map_comap_eq,hK,inf_comm]
  rw [← hr]
  exact (LinearEquiv.ofInjective F hF).finrank_eq

theorem actual_support_rank297
    (B : (i : R) → C i → V → K) (Γ : Matrix H R K)
    (f : Matrix ((i : R) × C i) Unit K)
    (r : Support131 B f →ₗ[K] (R → K))
    (hr : (pairValues B f).mulVecLin.rangeRestrict.comp r = LinearMap.id)
    (hΓ : Γ.rank = Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank = Fintype.card H →
      (fixedPairGale B Λ).rank ≤ (fixedPairGale B Γ).rank)
    (hSupport : ∀ (Λ : Matrix H R K) (f' : Matrix ((i : R) × C i) Unit K),
      Λ.rank = Fintype.card H → (fixedPairGale B Λ).rank = (fixedPairGale B Γ).rank →
      fixedPairGale B Λ * f' = 0 → (pairValues B f').rank ≤ (pairValues B f).rank)
    (hf : fixedPairGale B Γ * f = 0)
    (w : ℕ) (hw : w ≤ finrank K (Support131 B f))
    (hc : Fintype.card H ≤ Fintype.card R)
    (hFibres : ∀ i, finrank K ((Support131 B f).comap (pairFrame133 B i)) =
      finrank K (Support131 B f)-w) :
    finrank K (LinearMap.range (supportMotion133 B Γ f r))+
      (Fintype.card R-Fintype.card H)*finrank K (Support131 B f) =
      finrank K (LinearMap.ker (fixedPairGale B Γ).mulVecLin)+Fintype.card R*w := by
  let e := LinearEquiv.piCurry K (fun (i : R) (_ : C i) => K)
  let A₀ := (fixedPairGale B Γ).mulVecLin
  let A := A₀.comp e.symm.toLinearMap
  let P := Support131 B f
  let S := SupportRowSpace131 (H:=H) P
  let E : S.comap A ≃ₗ[K] WordVelocity133 B Γ f :=
    { toFun := fun x => ⟨e.symm x.val,x.property⟩
      invFun := fun y => ⟨e y.val,by
        change A₀ (e.symm (e y.val))∈S
        rw [e.symm_apply_apply]
        exact y.property⟩
      left_inv := by intro x; apply Subtype.ext; exact e.apply_symm_apply x.val
      right_inv := by intro y; apply Subtype.ext; exact e.symm_apply_apply y.val
      map_add' := by intro x y; apply Subtype.ext; exact map_add e.symm _ _
      map_smul' := by intro a x; apply Subtype.ext; exact map_smul e.symm _ _ }
  let d := (supportMotion133 B Γ f r).comp E.toLinearMap
  have hD : LinearMap.range d=LinearMap.range (supportMotion133 B Γ f r) := by
    change LinearMap.range ((supportMotion133 B Γ f r).comp E.toLinearMap)=_
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr E.surjective, Submodule.map_top]
  have hν : finrank K (LinearMap.ker A)=finrank K (LinearMap.ker A₀) := by
    let F : LinearMap.ker A ≃ₗ[K] LinearMap.ker A₀ :=
      { toFun := fun x => ⟨e.symm x.val,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)⟩
        invFun := fun y => ⟨e y.val,by
          apply LinearMap.mem_ker.mpr
          change A₀ (e.symm (e y.val))=0
          rw [e.symm_apply_apply]
          exact LinearMap.mem_ker.mp y.property⟩
        left_inv := by intro x; apply Subtype.ext; exact e.apply_symm_apply x.val
        right_inv := by intro y; apply Subtype.ext; exact e.symm_apply_apply y.val
        map_add' := by intro x y; apply Subtype.ext; exact map_add e.symm _ _
        map_smul' := by intro a x; apply Subtype.ext; exact map_smul e.symm _ _ }
    exact F.finrank_eq
  have hS : S ≤ LinearMap.range A := by
    intro v hv
    obtain ⟨x,hx⟩ := support_rows_in_gale_range294 B Γ f hΓ hmax hf v hv
    refine ⟨e x,?_⟩
    change A₀ (e.symm (e x))=v
    rw [e.symm_apply_apply]
    exact hx
  have hAuto (x : (i : R) → C i → K) (hx : ∀ i, pairFrame133 B i (x i) ∈ P) :
      A x∈S := by
    intro h
    have hEq : (fun v => (A x) (h,v))=∑ i, Γ h i • pairFrame133 B i (x i) := by
      funext v
      change (fixedPairGale B Γ * asColumn133 (e.symm x)) (h,v) ()=_
      rw [fixedPairGale_row]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pairFrame133,
        Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum,asColumn133,Matrix.of_apply,
        e,LinearEquiv.piCurry_symm_apply,Sigma.uncurry]
    rw [hEq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
  have hKer (x : S.comap A) : x∈LinearMap.ker d ↔
      ∀ i, pairFrame133 B i (x.val i)∈P := by
    have hread := support_motion_readout133 B Γ f r hr hΓ hmax hSupport hf (E x)
    have h := (support_motion_ker133 B Γ f r (E x) hread)
    exact h
  have hsp : finrank K S = (Fintype.card R-(Fintype.card R-Fintype.card H))*finrank K P := by
    rw [support_rows_finrank131]
    congr 1
    omega
  have result := literal_support_rank289 (pairFrame133 B) P A S hS d hAuto hKer
    (finrank K (LinearMap.ker A₀)) (Fintype.card R-Fintype.card H) (finrank K P) w
    (Nat.sub_le _ _) hw hν hsp hFibres
  rw [hD] at result
  exact result

#print axioms actual_contact_fibre_rank297
#print axioms actual_support_rank297
end
end RectangularH3.Projective.MotionLift
