import SharedSpineActualContactSamePointInputs
import SharedSpineActualContactCoefficient
import SharedSpineActualOutsideSpan

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

set_option maxHeartbeats 900000 in
/-- On the selected original Case 3a point, the retained outside minor
proves independence of the kept conormal values. The actual contact
pure-lift theorem then shows that the outside radical images span the
same support annihilator used in the exact contact charge. -/
theorem actual_case3a_outside_span_and_contact_charge
    {a b c r μ w m E p H ν σ : ℕ} {n q : Type} [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (pa : Fin r → Fin a) (pb : Fin r → Fin b)
    (hx : ∀ i, x i (pa i) ≠ 0) (hy : ∀ i, y i (pb i) ≠ 0)
    (N : RawIndex a b c → ℂ)
    (er : Fin μ ⊕ n ≃ RawArm a b c r) (ec : Fin μ ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN : originalNormalMatrix x y z *ᵥ N = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ μ)
    (hMaxNormal : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ)
      (z' : Fin r → Fin c → ℂ) (N' : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = μ → originalNormalMatrix x' y' z' *ᵥ N' = 0 →
      finrank ℂ (LinearMap.range (rawNormal N')) ≤ p)
    (hp : finrank ℂ (LinearMap.range (rawNormal N)) = p)
    (hpC : p < c)
    (keep : Fin w ↪ Fin r) (out : Fin r) (rows : Fin w → Vel a b)
    (hOut : Matrix.det (Matrix.of (fun h j : Fin w => rawNormal N (z (keep j))
      (pairD (x out) (rows h).1 (y out) (rows h).2))) ≠ 0) :
    let R := radialSpan x y
    let U i := rawPairZeroChart (pa i) (pb i)
    let D i := ((R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
    let V i := LinearMap.range (D i)
    ∀ (_hV : ∀ i, finrank ℂ (V i) = (a-1)+(b-1))
      (_hRad : ∀ i, finrank ℂ ((actualRawJ (x i) (y i) (z i) (rawNormal N) (U i)).map
        (D i)) = m)
      (_hE : finrank ℂ (Pair a b ⧸ R) = E) (_hEH : E=p+H)
      (_hν : ν + finrank ℂ (LinearMap.range (projectedMovingArm z (fun i => (V i).subtype))) = c*E)
      (_hσ : r*((a-1)+(b-1))=c*E+σ),
      ∃ T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ R)),
        (∀ e v, TensorProduct.curry T e (R.mkQ v) = rawNormal N e v) ∧
        let F := (TensorProduct.curry T).rangeRestrict
        let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
        ∃ J : Fin r → Submodule ℂ S,
          (∀ i, (J i).map S.subtype = (actualRawJ (x i) (y i) (z i) (rawNormal N) (U i)).map (D i)) ∧
          LinearIndependent ℂ (fun j => F (z (keep j))) ∧
          (⨆ i : {i : Fin r // i ∉ Set.range keep}, J i.val) = ⊤ ∧
          r*m = ν+σ+(c-p)*H+finrank ℂ (LinearMap.range (selectedTerm (fun i => F (z i)) J)) := by
  classical
  dsimp only
  intro hV hRad hE hEH hν hσ
  let R := radialSpan x y
  let U i := rawPairZeroChart (pa i) (pb i)
  let D i := ((R.mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
  let V i := LinearMap.range (D i)
  obtain ⟨T,hT,hAnn,hMaxT,J,hJ,hJin,hPure⟩ := actual_contact_inputs_same_zero_chart x y z pa pb hx hy N
    er ec hPivot (hN) (by simpa only [Fintype.card_fin] using hMax)
    (fun x' y' z' N' hr hn => (hMaxNormal x' y' z' N' (by simpa only [Fintype.card_fin] using hr) hn).trans hp.ge)
  let F := (TensorProduct.curry T).rangeRestrict
  let S := (LinearMap.range (TensorProduct.curry T)).dualCoannihilator
  have hpT : finrank ℂ (LinearMap.range (TensorProduct.curry T)) = p := by
    obtain ⟨T',hT',-,hR⟩ := actual_raw_normal_tensor_quotient x y z N hN
    have he : TensorProduct.curry T = TensorProduct.curry T' := by
      apply LinearMap.ext
      intro e
      apply LinearMap.ext
      intro v
      obtain ⟨u,rfl⟩ := R.mkQ_surjective v
      exact (hT e u).trans (hT' e u).symm
    rw [he,hR,hp]
  have hLI : LinearIndependent ℂ (fun j => F (z (keep j))) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    let B : Matrix (Fin w) (Fin w) ℂ := Matrix.of (fun h j =>
      rawNormal N (z (keep j)) (pairD (x out) (rows h).1 (y out) (rows h).2))
    have hBd : B *ᵥ d = 0 := by
      funext h
      let ev : LinearMap.range (TensorProduct.curry T) →ₗ[ℂ] ℂ :=
        { toFun := fun v => v.val (R.mkQ (pairD (x out) (rows h).1 (y out) (rows h).2))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have he := congrArg ev hd
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at he
      have hread (j : Fin w) : ev (F (z (keep j))) = B h j := hT _ _
      simp_rw [hread] at he
      change (∑ j, B h j * d j) = 0
      simpa only [mul_comm] using he
    have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hOut)
    have hz := Matrix.mulVec_injective_iff_isUnit.mpr hB (hBd.trans (Matrix.mulVec_zero B).symm)
    intro i
    exact congrFun hz i
  have hS (v : S) (f : Dual ℂ (Pair a b ⧸ R)) (hf : f ∈ LinearMap.range (TensorProduct.curry T)) :
      f v = 0 := (Submodule.mem_dualCoannihilator _).mp v.property f hf
  have hLift := contain_of_maximal_normal_and_contact z (fun i => (V i).subtype) T hAnn hMaxT S hS J hPure
  have hLift' : LinearMap.range ((LinearMap.ker F).subtype.rTensor S) ≤
      LinearMap.range (selectedTerm z J) := by
    unfold F
    rw [LinearMap.ker_rangeRestrict]
    exact hLift
  have hProper : finrank ℂ (LinearMap.range F) < finrank ℂ (Fin c → ℂ) := by
    change finrank ℂ (LinearMap.range (TensorProduct.curry T).rangeRestrict) < _
    rw [(TensorProduct.curry T).range_rangeRestrict,finrank_top,Module.finrank_pi,Fintype.card_fin]
    change finrank ℂ (LinearMap.range (TensorProduct.curry T)) < c
    rwa [hpT]
  have hSpan := actual_outside_contact_span_of_pure_lifts z J F keep hLI hProper hLift'
  have hm i : finrank ℂ (J i) = m := by
    rw [← Submodule.finrank_map_subtype_eq S (J i), hJ i]
    exact hRad i
  have hc : finrank ℂ (Fin c → ℂ) = c := by simp
  have hCharge := actual_contact_coefficient_from_pure_lifts z V T hAnn hMaxT J hJin hm hV hc hE hpT hEH hν hσ hPure
  exact ⟨T,hT,J,hJ,hLI,hSpan,hCharge⟩

#print axioms actual_case3a_outside_span_and_contact_charge
end RectangularH3.SharedSpine.Literal
