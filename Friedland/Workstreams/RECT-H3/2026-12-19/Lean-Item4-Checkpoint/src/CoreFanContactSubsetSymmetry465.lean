import CoreFanContactRelabel292
import CoreFanActualFilteredContact463
import CoreFanSubsetFlag459

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

/-- Every selected contact span modulo the original radial space has
the same dimension as every other subset of the same size on one
generic Gram chart. The comparison transports each actual local
bordered contact, and never varies the chosen conormal. -/
theorem actual_filtered_quotient_symmetry465 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let S := actualFilteredContact463 Sum.inl (fanRawWord307 e) x
      let R := rawRadialSpan313 (x ∘ Sum.inl)
      ∀ U V : Finset (Fin r), U.card=V.card →
        finrank ℂ ((S U).map R.mkQ)=finrank ℂ ((S V).map R.mkQ)) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  let S (x : Arm293 a b c r ⊕ J → ℂ) := actualFilteredContact463 Sum.inl (fanRawWord307 e) x
  let R (x : Arm293 a b c r ⊕ J → ℂ) := rawRadialSpan313 (x ∘ Sum.inl)
  choose n hOpen using fun U : Finset (Fin r) => actual_filtered_contact_rank_open463 Sum.inl (fanRawWord307 e) U
  have hGood : Generic (fun x : Arm293 a b c r ⊕ J → ℂ => eval x (fanRawPolyDen307 e)≠0) :=
    ⟨_,hD,fun _ h => h⟩
  have hEq (U V : Finset (Fin r)) (hc : U.card=V.card) : n U=n V := by
    obtain ⟨π,hπ⟩ := same_card_has_relabel459 U V hc
    obtain ⟨x,⟨hx,hv⟩,hu⟩ := ((hGood.and (hOpen V)).and
      (fan_contact_generic_relabel292 (hOpen U) (fanRawWordPerm308 π))).nonempty
    rw [← hu,← hv,actual_filtered_contact_relabel463 e U V π hπ x hx]
  have hDim (x) (U : Finset (Fin r)) :
      finrank ℂ ((S x U).map (R x).mkQ)+finrank ℂ (R x)=finrank ℂ (S x U) := by
    let F := (R x).mkQ.domRestrict (S x U)
    have hr := F.finrank_range_add_finrank_ker
    have hR : R x≤S x U := le_sup_right
    have hRange : range F=(S x U).map (R x).mkQ := by
      change range ((R x).mkQ.comp (S x U).subtype)=_
      rw [LinearMap.range_comp,Submodule.range_subtype]
    have hKer : ker F=(R x).comap (S x U).subtype := by
      rw [LinearMap.ker_domRestrict,Submodule.ker_mkQ]
    rw [hRange,hKer,(Submodule.comapSubtypeEquivOfLe hR).finrank_eq] at hr
    exact hr
  apply (generic_forall hOpen).mono
  intro x hx
  change ∀ U V : Finset (Fin r), U.card=V.card →
    finrank ℂ ((S x U).map (R x).mkQ)=finrank ℂ ((S x V).map (R x).mkQ)
  intro U V hc
  have hu := hDim x U
  have hv := hDim x V
  have hUV : finrank ℂ (S x U)=finrank ℂ (S x V) :=
    (hx U).trans ((hEq U V hc).trans (hx V).symm)
  omega

#print axioms actual_filtered_quotient_symmetry465
end
end RectangularH3.FortyEight.SmallWide
