import CoreFanCoefficientPhysicalWidth509
import CoreFanMarkedPrefix488

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

set_option maxHeartbeats 1200000 in
/-- The actual first loss and quotient width are numerically constant
on one generic chart, so the small/strict-large choice is made once. -/
theorem actual_physical_width_branch510 {a b c r : ℕ} {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0) (hr : 0<r) :
    ∃ w g : ℕ, Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let f := fanRawWord307 (r:=r) e
      let R := rawRadialSpan313 (x ∘ Sum.inl)
      let S := extendedContact308 Sum.inl f x
      let T := rawPairTangent313 (x ∘ Sum.inl)
      let Z := actualCoefficient460 Sum.inl f x
      finrank ℂ (Z (originalMarkedPrefix488 r 0))=w+g ∧
      finrank ℂ (Z (originalMarkedPrefix488 r 1))=g ∧
      ∀ i, finrank ℂ (range ((S.map R.mkQ).mkQ.comp ((T i).map R.mkQ).subtype))=w) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  let f := fanRawWord307 (r:=r) e
  let i₀ : Fin r := ⟨0,hr⟩
  obtain ⟨d,A,hA⟩ := fan_weighted_flag_matrix382 Sum.inl f
  let M := subsetFlagMatrix459 Sum.inl A
  have hRank (U : Finset (Fin r)) : ∃ n, Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      finrank ℂ (actualCoefficient460 Sum.inl f x U)=n) := by
    obtain ⟨n,_,hOpen⟩ := fan_global_rank_open306 (M U)
    refine ⟨a*b-n,(hA.and hOpen).mono ?_⟩
    intro x hx
    have hk := actual_coefficient_kernel460 Sum.inl f A x hx.1.1 U
    have h := ((M U).map (eval x)).mulVecLin.finrank_range_add_finrank_ker
    change ((M U).map (eval x)).rank + _ = _ at h
    rw [hx.2,show M U=subsetFlagMatrix459 Sum.inl A U from rfl,hk,
      Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    omega
  obtain ⟨p,hp⟩ := hRank ∅
  obtain ⟨g,hg⟩ := hRank {i₀}
  have hO := (hp.and hg).and (raw_coefficient_symmetric460 e hD)
  have hpre0 : originalMarkedPrefix488 r 0 = ∅ := by simp [originalMarkedPrefix488]
  have hpre1 : originalMarkedPrefix488 r 1 = {i₀} := by
    rw [original_marked_prefix_succ488 hr,hpre0]
    rfl
  refine ⟨p-g,g,hO.mono ?_⟩
  intro x hx
  dsimp only
  let Z := actualCoefficient460 Sum.inl f x
  have h0 : finrank ℂ (Z ∅)=p := hx.1.1
  have h1 : finrank ℂ (Z {i₀})=g := hx.1.2
  have hSame (i : Fin r) : finrank ℂ (Z {i})=g := (hx.2 {i} {i₀} (by simp)).trans h1
  have hW (i : Fin r) := actual_coefficient_physical_width509 Sum.inl f x i
  have hNonneg : g≤p := by
    have h := hW i₀
    dsimp only at h
    change finrank ℂ (Z {i₀}) + _ = finrank ℂ (Z ∅) at h
    rw [h1,h0] at h
    omega
  refine ⟨?_,?_,fun i => ?_⟩
  · change finrank ℂ (Z (originalMarkedPrefix488 r 0))=_
    rw [hpre0,h0,Nat.sub_add_cancel hNonneg]
  · change finrank ℂ (Z (originalMarkedPrefix488 r 1))=g
    rw [hpre1,h1]
  · have h := hW i
    dsimp only at h
    change finrank ℂ (Z {i}) + _ = finrank ℂ (Z ∅) at h
    rw [hSame i,h0] at h
    exact Nat.eq_sub_of_add_eq' h

#print axioms actual_physical_width_branch510
end
end RectangularH3.FortyEight.SmallWide
