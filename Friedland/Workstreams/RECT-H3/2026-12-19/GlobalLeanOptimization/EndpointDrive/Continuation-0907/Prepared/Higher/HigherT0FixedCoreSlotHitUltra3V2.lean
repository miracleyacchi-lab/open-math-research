import HigherActualT0ObstructionHit
import HigherActualTwoContactPhysical

namespace RectangularH3.LowDeficit
open Module MvPolynomial Matrix RectangularH3.FiveCorePoles.Cotangent

/-- In HIGHER §3 at t=0, install a concrete nonzero minor modulo the
fixed private core using the very same spare slot assignments that
supply the scalar record. No comparison determinant is assumed. -/
set_option maxHeartbeats 650000 in
theorem higher_t0_fixed_core_slot_hit
    {G I S U M : Type*} [Fintype G] [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S] [DecidableEq U] [Fintype M] {m : G → ℕ} {B H h : ℕ}
    (actual : (Bool ⊕ I) → (U → ℂ) →ₗ[ℂ] (Fin H → ℂ))
    (Bscalar : Basis (M ⊕ (Σ s, Fin (m s))) ℂ ((Bool ⊕ I) → (Bool ⊕ S) → ℂ))
    (slot : ∀ s, Fin (m s) × Fin h ↪ Fin B)
    (F : Matrix (Fin H) (Fin h × Fin B) ℂ)
    (A : (Σ s, Fin (m s)) → Matrix (Fin H) (Fin h × Fin B) ℂ)
    (hF : Function.Surjective F.mulVec)
    (hmark : ∀ (m₀ : M) (q : TwoContactCells I S),
      Bscalar (.inl m₀) (higherTwoContactCell q).val.1 (higherTwoContactCell q).val.2 = 0)
    (budget : finrank ℂ ((Fin H → ℂ) ⧸ Submodule.span ℂ
      (Set.range (fun q : Bool × U => actual (.inl q.1) (Pi.single q.2 1))))
      ≤ Fintype.card (TwoContactCells I S)) :
    ∃ scale : ℂ, scale ≠ 0 ∧ ∃ z : higherReserveVariable G m B h → ℂ,
      (∀ s, LinearIndependent ℂ (higherReserveSlotValue z s).col) ∧
      (∃ Gmap : G → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ), ∀ s j,
        Gmap s ((higherReserveSlotValue z s).col j) =
          scale • (F.submatrix id (fun x => (j.2,x))).mulVec ((higherReserveSlotValue z s).col j)) ∧
      let C := higher_t0_load_row Bscalar
        (fun j k => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) (j,k)))
      ∀ ell : (Fin H → ℂ) →ₗ[ℂ] ℂ,
        (∀ b x u v, ell (higher_t0_quotient actual C
          (higher_t0_pair_tangent (.inl b) (Pi.single (.inl b) 1) x u v)) = 0) →
        ell = 0 := by
  classical
  let W := Fin H → ℂ
  let R := Submodule.span ℂ (Set.range (fun q : Bool × U => actual (.inl q.1) (Pi.single q.2 1)))
  let d := finrank ℂ (W ⧸ R)
  let β := Module.finBasis ℂ (W ⧸ R)
  let qmap := β.equivFun.toLinearMap.comp R.mkQ
  let j : Fin d ↪ TwoContactCells I S :=
    (Fin.castLEEmb budget).trans (Fintype.equivFin (TwoContactCells I S)).symm.toEmbedding
  let pick : Fin d ↪ (Bool ⊕ I) × (Bool ⊕ S) :=
    (j.trans higherTwoContactCell).trans (Function.Embedding.subtype _)
  let read : ((Bool ⊕ I) → (Bool ⊕ S) → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun x k => x (pick k).1 (pick k).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  choose lift hlift using fun k : Fin d => R.mkQ_surjective (β k)
  let Q : ((Bool ⊕ I) → (Bool ⊕ S) → ℂ) →ₗ[ℂ] W :=
    (Fintype.linearCombination ℂ
      lift).comp read
  have hQ (x : (Bool ⊕ I) → (Bool ⊕ S) → ℂ) :
      qmap (Q x) = fun k => x (pick k).1 (pick k).2 := by
    change β.equivFun (R.mkQ (∑ k, x (pick k).1 (pick k).2 • lift k)) = _
    have heq : R.mkQ (∑ k, x (pick k).1 (pick k).2 • lift k) =
        ∑ k, x (pick k).1 (pick k).2 • β k := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul,hlift k]
    rw [heq, ← β.equivFun_symm_apply, LinearEquiv.apply_symm_apply]
  have hQm (m₀ : M) : Q (Bscalar (.inl m₀)) = 0 := by
    change (∑ k, Bscalar (.inl m₀) (pick k).1 (pick k).2 • lift k) = 0
    apply Finset.sum_eq_zero
    intro k _
    change Bscalar (.inl m₀) (higherTwoContactCell (j k)).val.1
      (higherTwoContactCell (j k)).val.2 • _ = 0
    rw [hmark,zero_smul]
  let a : Matrix (Fin d) (Fin d) (MvPolynomial (((Bool ⊕ I) × (Bool ⊕ S)) × Fin H) ℂ) :=
    Matrix.of fun i k => ∑ t : Fin H, MvPolynomial.C (qmap (Pi.single t 1) i) * X (pick k,t)
  let p := a.det
  have he (v : (((Bool ⊕ I) × (Bool ⊕ S)) × Fin H) → ℂ) :
      eval v p = (Matrix.of fun (i k : Fin d) => qmap (fun t => v (pick k,t)) i).det := by
    unfold p
    rw [(eval v).map_det]
    congr 1
    ext i k
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,a,Matrix.of_apply,map_sum,
      map_mul,eval_C,eval_X]
    have hs : (∑ t : Fin H, v (pick k,t) • Pi.single t (1:ℂ)) =
        fun t => v (pick k,t) := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    have hv := congrArg (fun w => qmap w i) hs
    change qmap (∑ t : Fin H, v (pick k,t) • Pi.single t (1:ℂ)) i =
      qmap (fun t => v (pick k,t)) i at hv
    rw [← hv]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro _ _
    exact mul_comm _ _
  have hp : eval (fun x => Q (thirdPureRow (Pi.single x.1.1 1) (Pi.single x.1.2 1)) x.2) p ≠ 0 := by
    rw [he]
    have hid : (Matrix.of fun (i k : Fin d) => qmap
        (fun t => Q (thirdPureRow (Pi.single (pick k).1 1) (Pi.single (pick k).2 1)) t) i) = 1 := by
      ext i k
      change qmap (Q (thirdPureRow (Pi.single (pick k).1 1) (Pi.single (pick k).2 1))) i =
        (1 : Matrix (Fin d) (Fin d) ℂ) i k
      rw [hQ]
      simp only [thirdPureRow,Pi.single_apply,smul_eq_mul,Matrix.one_apply]
      by_cases hi : i = k
      · subst k
        simp
      · by_cases a : (pick i).1 = (pick k).1
        · have b : (pick i).2 ≠ (pick k).2 := fun b => hi (pick.injective (Prod.ext a b))
          simp [hi,a,b]
        · simp [hi,a]
    rw [hid,Matrix.det_one]
    exact one_ne_zero
  obtain ⟨scale,hs,z,hz,hG,hD⟩ := higher_t0_obstruction_hit Bscalar slot F A hF p Q hQm hp
  refine ⟨scale,hs,z,hz,hG,?_⟩
  dsimp only
  let C := higher_t0_load_row Bscalar
    (fun j k => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) (j,k)))
  intro ell norm
  have han := higher_two_physical_common_normal actual C ell norm
  have hR : R ≤ LinearMap.ker ell := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,u⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (han (.inl (.inl (b,.inr u))))
  let ℓ := (R.liftQ ell hR).comp β.equivFun.symm.toLinearMap
  have hq (u : TwoContactCells I S) :
      ell (C (higherTwoContactCell u).val.1 (Pi.single (higherTwoContactCell u).val.2 1)) = 0 := by
    rcases u with ((⟨b,t⟩|⟨i,b⟩)|b)
    · exact han (.inl (.inl (b,.inl t)))
    · exact han (.inl (.inr (i,b)))
    · exact han (.inr b)
  let N : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i k =>
    qmap (C (pick k).1 (Pi.single (pick k).2 1)) i
  have hn : N.det ≠ 0 := by
    change eval (fun x => C x.1.1 (Pi.single x.1.2 1) x.2) p ≠ 0 at hD
    rw [he] at hD
    exact hD
  have surv : Function.Surjective N.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  apply LinearMap.ext
  intro w
  have hw (w : W) : ℓ (qmap w) = ell w := by
    change (R.liftQ ell hR) (β.equivFun.symm (β.equivFun (R.mkQ w))) = ell w
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hsum (v : Fin d → ℂ) : N.mulVec v = ∑ k, v k • qmap (C (pick k).1 (Pi.single (pick k).2 1)) := by
    funext i
    simp [Matrix.mulVec,dotProduct,N,Finset.sum_apply,mul_comm]
  obtain ⟨v,hv⟩ := surv (qmap w)
  rw [LinearMap.zero_apply,← hw w,← hv,hsum v,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul,hw,hq (j k),smul_zero]

#print axioms higher_t0_fixed_core_slot_hit
end RectangularH3.LowDeficit
