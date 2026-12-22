import HigherT0ProjectedCells0925Relink1300
import HigherActualTwoContactPhysicalRelink1300

namespace RectangularH3.LowDeficit
open Module MvPolynomial Matrix RectangularH3.FiveCorePoles.Cotangent

variable {I : Type*} {B H h : ℕ}

/-- Core contributions to the same physical reserve slots used by the
scalar record produced below. -/
def higherT0PhysicalSlotLead
    (actual : I → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ)) (own : Fin h → I) :
    Matrix (Fin H) (Fin h × Fin B) ℂ :=
  Matrix.of fun i s => actual (own s.1) (Pi.single s.2 1) i

def higherT0PhysicalSlotOffset [Fintype I]
    (actual : I → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ)) (base : I → ℂ) :
    Matrix (Fin H) (Fin h × Fin B) ℂ :=
  Matrix.of fun i s => ∑ j, base j * actual j (Pi.single s.2 1) i

set_option maxHeartbeats 480000 in
/-- A literal quotient minor modulo the fixed private image is nonzero
on one actual independent-slot assignment in HIGHER §3 at t=0. The
leading and offset matrices read the original core rows, not separate
parameters. Replacing unused core rows by the constructed spare maps
does not change the common-normal conclusion. -/
theorem higher_t0_fixed_core_slot_hit
    {G S M : Type*} [Fintype G] [Fintype I] [Fintype S] [DecidableEq I]
    [DecidableEq S] [Fintype M] {m : G → ℕ}
    (actual : (Bool ⊕ I) → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ))
    (Bscalar : Basis (M ⊕ (Σ s, Fin (m s))) ℂ ((Bool ⊕ I) → (Bool ⊕ S) → ℂ))
    (slot : ∀ s, Fin (m s) × Fin h ↪ Fin B)
    (own : Fin h → (Bool ⊕ I)) (base : (Σ s, Fin (m s)) → (Bool ⊕ I) → ℂ)
    (hF : Function.Surjective (higherT0PhysicalSlotLead actual own).mulVec)
    (hmark : ∀ (m₀ : M) (q : TwoContactCells I S),
      Bscalar (.inl m₀) (higherTwoContactCell q).val.1 (higherTwoContactCell q).val.2 = 0)
    (budget : finrank ℂ ((Fin H → ℂ) ⧸ Submodule.span ℂ
      (Set.range (fun q : Bool × Fin B => actual (.inl q.1) (Pi.single q.2 1))))
      ≤ Fintype.card (TwoContactCells I S)) :
    let F := higherT0PhysicalSlotLead actual own
    let A := fun t => higherT0PhysicalSlotOffset (h:=h) actual (base t)
    ∃ scale : ℂ, scale ≠ 0 ∧ ∃ z : higherReserveVariable G m B h → ℂ,
      (∀ s, LinearIndependent ℂ (higherReserveSlotValue z s).col) ∧
      (∃ Gmap : G → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ), ∀ s j,
        Gmap s ((higherReserveSlotValue z s).col j) =
          scale • (F.submatrix id (fun x => (j.2,x))).mulVec ((higherReserveSlotValue z s).col j)) ∧
      let C := higher_t0_load_row Bscalar
        (fun j k => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) (j,k)))
      ∀ (real : (Bool ⊕ I) → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ)),
        (∀ b, real (.inl b) = actual (.inl b)) →
        ∀ ell : (Fin H → ℂ) →ₗ[ℂ] ℂ,
        (∀ b x u v, ell (higher_t0_quotient real C
          (higher_t0_pair_tangent (.inl b) (Pi.single (.inl b) 1) x u v)) = 0) →
        ell = 0 := by
  classical
  let F := higherT0PhysicalSlotLead actual own
  let A := fun t => higherT0PhysicalSlotOffset (h:=h) actual (base t)
  let W := Fin H → ℂ
  let R := Submodule.span ℂ (Set.range (fun q : Bool × Fin B => actual (.inl q.1) (Pi.single q.2 1)))
  let d := finrank ℂ (W ⧸ R)
  let β := Module.finBasis ℂ (W ⧸ R)
  let qmap := β.equivFun.toLinearMap.comp R.mkQ
  have hqmap : Function.Surjective qmap := β.equivFun.surjective.comp R.mkQ_surjective
  let j : Fin d ↪ TwoContactCells I S :=
    (Fin.castLEEmb budget).trans (Fintype.equivFin (TwoContactCells I S)).symm.toEmbedding
  let pick : Fin d ↪ (Bool ⊕ I) × (Bool ⊕ S) :=
    (j.trans higherTwoContactCell).trans (Function.Embedding.subtype _)
  let p := higherProjectedCellDet qmap pick
  obtain ⟨Q,hQm,hp⟩ := higher_projected_cell_comparison qmap hqmap pick
    (fun m₀ => Bscalar (.inl m₀)) (fun m₀ k => hmark m₀ (j k))
  obtain ⟨scale,hs,z,hz,hG,hD⟩ := higher_t0_obstruction_hit Bscalar slot F A hF p Q hQm hp
  refine ⟨scale,hs,z,hz,hG,?_⟩
  dsimp only
  let C := higher_t0_load_row Bscalar
    (fun j k => eval z (slotPrescriptionPolynomial (fun t => scale • F + A t) (j,k)))
  intro real hreal ell norm
  have han := higher_two_physical_common_normal actual C ell (by
    intro b x u v
    have hn := norm b x u v
    rw [higher_t0_pair_tangent_eval,hreal b] at hn
    rwa [higher_t0_pair_tangent_eval])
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
    change eval (fun x => C x.1.1 (Pi.single x.1.2 1) x.2) (higherProjectedCellDet qmap pick) ≠ 0 at hD
    rw [higher_projected_cell_det_eval] at hD
    exact hD
  have surv : Function.Surjective N.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  apply LinearMap.ext
  intro w
  have hw (w : W) : ℓ (qmap w) = ell w := by
    change (R.liftQ ell hR) (β.equivFun.symm (β.equivFun (R.mkQ w))) = ell w
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hsum (v : Fin d → ℂ) :
      N.mulVec v = ∑ k, v k • qmap (C (pick k).1 (Pi.single (pick k).2 1)) := by
    funext i
    simp [Matrix.mulVec,dotProduct,N,Finset.sum_apply,mul_comm]
  obtain ⟨v,hv⟩ := surv (qmap w)
  rw [LinearMap.zero_apply,← hw w,← hv,hsum v,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul,hw]
  have hqk : ell (C (pick k).1 (Pi.single (pick k).2 1)) = 0 := hq (j k)
  rw [hqk,smul_zero]

#print axioms higher_t0_fixed_core_slot_hit
end RectangularH3.LowDeficit
