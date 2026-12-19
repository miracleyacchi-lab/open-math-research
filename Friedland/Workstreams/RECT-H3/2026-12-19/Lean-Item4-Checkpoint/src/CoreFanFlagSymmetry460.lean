import CoreFanContactRelabel292
import CoreFanSubsetFlag459
import CoreFanMultiMarked293

/-! Equal-cardinality coefficient intersections have equal dimensions
on one generic open of the *original* Gram configuration. The
matrix frames need not themselves be equivariant: the actual kernels
are identified before applying the label permutation. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial RectangularH3.Contact RectangularH3.Projective.MotionLift
noncomputable section

def actualCoefficient460 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (U : Finset (Fin r)) : Submodule ℂ (Fin a × Fin b → ℂ) :=
  ((extendedContact308 inc f x).dualAnnihilator).comap
      (dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap ⊓
    ⨅ i : U, ker (fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i.val).mulVecLin

theorem actual_coefficient_kernel460 {a b c r d : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (A : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ)) (x : σ → ℂ)
    (hFlag : ∀ v, (A.map (eval x))*ᵥ v=0 ↔
      dotProductEquiv ℂ (Fin a × Fin b) v∈(extendedContact308 inc f x).dualAnnihilator)
    (U : Finset (Fin r)) :
    ker ((subsetFlagMatrix459 inc A U).map (eval x)).mulVecLin=actualCoefficient460 inc f x U := by
  ext v
  rw [subset_flag_matrix_read459,actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨(hFlag v).mp (LinearMap.mem_ker.mp ha),fun i => LinearMap.mem_ker.mpr (hb i.val i.property)⟩
  · rintro ⟨ha,hb⟩
    exact ⟨LinearMap.mem_ker.mpr ((hFlag v).mpr ha),fun i hi => LinearMap.mem_ker.mp (hb ⟨i,hi⟩)⟩

theorem raw_coefficient_relabel460 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (U V : Finset (Fin r)) (π : Equiv.Perm (Fin r))
    (hπ : ∀ i, i∈U ↔ π i∈V) (x : Arm293 a b c r ⊕ J → ℂ)
    (hx : eval x (fanRawPolyDen307 s)≠0) :
    actualCoefficient460 Sum.inl (fanRawWord307 s) (x ∘ fanRawWordPerm308 π) U =
      actualCoefficient460 Sum.inl (fanRawWord307 s) x V := by
  have hP (i : Fin r) :
      fixedPairMatrix364 (literalMarkOf294 ((x ∘ fanRawWordPerm308 π) ∘ Sum.inl)) i =
        fixedPairMatrix364 (literalMarkOf294 (x ∘ Sum.inl)) (π i) := by
    have h := contact_pair_relabel457 (literalMarkOf294 (x ∘ Sum.inl)) π i
    exact congrArg Matrix.transpose h
  ext z
  rw [actualCoefficient460,actualCoefficient460,raw_contact_relabel457 s π x hx]
  simp only [Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,hP]
  constructor
  · rintro ⟨hZ,h⟩
    refine ⟨hZ,fun j => ?_⟩
    have hj : π.symm j.val∈U := (hπ _).mpr (by simp)
    simpa only [Equiv.apply_symm_apply] using h ⟨π.symm j.val,hj⟩
  · rintro ⟨hZ,h⟩
    exact ⟨hZ,fun i => h ⟨π i.val,(hπ _).mp i.property⟩⟩

theorem raw_coefficient_symmetric460 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) s≠0) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      ∀ U V : Finset (Fin r), U.card=V.card →
        finrank ℂ (actualCoefficient460 Sum.inl (fanRawWord307 s) x U)=
          finrank ℂ (actualCoefficient460 Sum.inl (fanRawWord307 s) x V)) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n:ℂ)) Nat.cast_injective
  obtain ⟨d,A,hA⟩ := fan_weighted_flag_matrix382 Sum.inl (fanRawWord307 s)
  let M := subsetFlagMatrix459 Sum.inl A
  choose n hn hOpen using fun U : Finset (Fin r) => fan_global_rank_open306 (M U)
  have hDomain : Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
    eval x (fanRawPolyDen307 s)≠0) := ⟨_,hD,fun _ h => h⟩
  have hD0 (U : Finset (Fin r)) :
      Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
        finrank ℂ (actualCoefficient460 Sum.inl (fanRawWord307 s) x U)=a*b-n U) := by
    apply (hA.and (hOpen U)).mono
    intro x hx
    have hk := actual_coefficient_kernel460 Sum.inl (fanRawWord307 s) A x hx.1.1 U
    have h := ((M U).map (eval x)).mulVecLin.finrank_range_add_finrank_ker
    change ((M U).map (eval x)).rank + _ = _ at h
    rw [hx.2,show M U=subsetFlagMatrix459 Sum.inl A U from rfl,hk,
      Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
    omega
  have hEq (U V : Finset (Fin r)) (h : U.card=V.card) : a*b-n U=a*b-n V := by
    obtain ⟨π,hπ⟩ := same_card_has_relabel459 U V h
    obtain ⟨x,⟨hx,hv⟩,hu⟩ := ((hDomain.and (hD0 V)).and
      (fan_contact_generic_relabel292 (hD0 U) (fanRawWordPerm308 π))).nonempty
    rw [← hu,← hv,raw_coefficient_relabel460 s U V π hπ x hx]
  exact (generic_forall hD0).mono (fun x hx U V h =>
    (hx U).trans ((hEq U V h).trans (hx V).symm))

#print axioms raw_coefficient_symmetric460
end
end RectangularH3.FortyEight.SmallWide
