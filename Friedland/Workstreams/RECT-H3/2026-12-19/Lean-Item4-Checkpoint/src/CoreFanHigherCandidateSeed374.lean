import CoreFanHigherCandidateRead373
import CoreFanHigherConcrete355

/-! A concrete witness for every augmented rank test. The quotient is
the direct sum of the m donor blocks and a final D-coordinate block; the
h-th and last candidate planes both project onto all of D. They may be
equal in this rank seed, since only the chart-only probe is asked to
pass the arbitrary polynomial. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem higherRawRecoversDonor374 {m d : ℕ} {Q : Type} [Fintype Q]
    (A : (Fin m→HigherV216 ℂ d) →ₗ[ℂ] (Q→ℂ))
    (B C₀ : HigherV216 ℂ d →ₗ[ℂ] (Q→ℂ)) :
    let M := fun j => LinearMap.toMatrix' (higherOriginalCandidate367 A B C₀ j)
    higherRawDonor373 M=A := by
  let M := fun j => LinearMap.toMatrix' (higherOriginalCandidate367 A B C₀ j)
  change higherRawDonor373 M=A
  apply LinearMap.ext
  intro x
  have h (i : Fin m) : higherRawDonor373 M (Pi.single i (x i)) = A (Pi.single i (x i)) := by
    let S := LinearMap.single ℂ (fun _ : Fin m => HigherV216 ℂ d) i
    have he : (higherRawDonor373 M).comp S = A.comp S := by
      apply LinearMap.toMatrix'.injective
      exact higherOriginalRaw_eq373 (m:=m) (d:=d) (Q:=Q) M (.some (.some i))
    exact DFunLike.congr_fun he (x i)
  rw [←higherRowSum352 (higherRawDonor373 M) x,←higherRowSum352 A x]
  exact Finset.sum_congr rfl fun i _ => h i

theorem higherCanonical_seed374 {m d D : ℕ} {Q : Type} [Fintype Q]
    (hD : D≤d+1) (hDim : Fintype.card Q=m*(d+1)+D) :
    ∃ M : HigherMarked365 m → Matrix Q (Fin (d+1)) ℂ, HigherCandidateRanks371 M := by
  classical
  let X := Fin m→HigherV216 ℂ d
  have hCard : Fintype.card (HigherGraphOut364 m d D) = Fintype.card Q := by
    simp [HigherGraphOut364,hDim]
  let e : Q ≃ HigherGraphOut364 m d D := (Fintype.equivOfCardEq hCard).symm
  let iso : (HigherGraphOut364 m d D → ℂ) ≃ₗ[ℂ] (Q→ℂ) :=
    { toFun := fun x q => x (e q)
      invFun := fun x q => x (e.symm q)
      left_inv := fun x => funext fun q => by simp
      right_inv := fun x => funext fun q => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let O := higherPhysicalQuotient364 iso
  let A : X →ₗ[ℂ] (Q→ℂ) := O.toLinearMap.comp (LinearMap.inl ℂ X (Fin D→ℂ))
  let F := higherCanonicalFirst355 (m:=m) hD
  let B := O.toLinearMap.comp F
  let M := fun j => LinearMap.toMatrix' (higherOriginalCandidate367 A B B j)
  refine ⟨M,(higherCandidateRanks_iff373 M).mpr ?_⟩
  have hA : higherRawDonor373 M=A := higherRawRecoversDonor374 A B B
  have hB : (M (.some none)).mulVecLin=B := Matrix.toLin'_toMatrix' _
  have hC : (M none).mulVecLin=B := Matrix.toLin'_toMatrix' _
  rw [hA,hB,hC]
  have ha : Function.Injective A := by
    intro x y eq
    exact congrArg Prod.fst (O.injective eq)
  have hb : Function.Surjective (fun z : X × HigherV216 ℂ d => A z.1+B z.2) := by
    intro y
    obtain ⟨⟨u,w⟩,hw⟩ := O.surjective y
    obtain ⟨v,hv⟩ := higherCanonical_onto355 (m:=m) hD w
    refine ⟨(u-(F v).1,v),?_⟩
    change O (u-(F v).1,0)+O (F v)=y
    rw [←map_add]
    convert hw using 1
    congr 1
    apply Prod.ext
    · exact sub_add_cancel _ _
    · change (0 : Fin D→ℂ)+(F v).2=w
      rw [zero_add]
      exact hv
  refine ⟨ha,hb,hb,fun i x v hx hv => ?_⟩
  have hz : (x,0)+F v = 0 := by
    apply O.injective
    rw [map_add,map_zero]
    exact hv
  have he := congrFun (congrArg Prod.fst hz) i
  change x i+v=0 at he
  rwa [hx,zero_add] at he

#print axioms higherCanonical_seed374
end
end RectangularH3.FortyEight.SmallWide
