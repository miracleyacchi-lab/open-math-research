import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

namespace RectangularH3.SmallWide.NearRep150
open Submodule LinearMap
noncomputable section
variable {F X Y V : Type*} [Field F]
variable [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
variable [AddCommGroup V] [Module F V]

/-- Extend a prescribed marked section to a right inverse, leaving
every vector of the marked image unchanged. -/
theorem extend_marked_section (P : X→ₗ[F] V) (hP : Function.Surjective P)
    (A : Submodule F V) (u : A→ₗ[F] X) (hu : P.comp u=A.subtype) :
    ∃ S : V→ₗ[F] X, P.comp S=LinearMap.id ∧ S.comp A.subtype=u := by
  obtain ⟨R,hR⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
  obtain ⟨B,hB⟩ := A.exists_isCompl
  let p := A.projectionOnto B hB
  let S := u.comp p + R.comp (LinearMap.id - A.subtype.comp p)
  have hRu (x : V) : P (R x)=x := DFunLike.congr_fun hR x
  have hU (x : A) : P (u x)=x.val := DFunLike.congr_fun hu x
  refine ⟨S,?_ ,?_⟩
  · apply LinearMap.ext
    intro x
    change P (u (p x)+R (x-(p x).val))=x
    rw [map_add,hU,hRu]
    abel
  · apply LinearMap.ext
    intro a
    have hp : p a.val=a := Submodule.projectionOnto_apply_left hB a
    change u (p a.val)+R (a.val-(p a.val).val)=u a
    rw [hp,sub_self,map_zero,add_zero]

/-- The section controls the actual coordinates of the kernel splitting. -/
theorem split_at_marked_section (P : X→ₗ[F] V) (S : V→ₗ[F] X)
    (hPS : P.comp S=LinearMap.id) :
    ∃ E : (LinearMap.ker P × V) ≃ₗ[F] X,
      (∀ k v,P (E (k,v))=v) ∧ ∀ v,E (0,v)=S v := by
  let T := (LinearMap.ker P).subtype.coprod S
  have hs (v : V) : P (S v)=v := DFunLike.congr_fun hPS v
  have hT (k : LinearMap.ker P) (v : V) : P (T (k,v))=v := by
    change P (k.val+S v)=v
    rw [map_add,k.property,hs,zero_add]
  have hi : Function.Injective T := by
    rintro ⟨k,v⟩ ⟨k',v'⟩ hx
    have hv := (hT k v).symm.trans ((congrArg P hx).trans (hT k' v'))
    subst v'
    apply Prod.ext
    · apply Subtype.ext
      change k.val+S v=k'.val+S v at hx
      exact add_right_cancel hx
    · rfl
  have ho : Function.Surjective T := by
    intro x
    let k : LinearMap.ker P :=
      ⟨x-S (P x),LinearMap.mem_ker.mpr (by rw [map_sub,hs,sub_self])⟩
    exact ⟨(k,P x),sub_add_cancel _ _⟩
  let E := LinearEquiv.ofBijective T ⟨hi,ho⟩
  refine ⟨E,hT,fun v => ?_⟩
  change (0:X)+S v=S v
  exact zero_add _

/-- Build one genuinely invertible label-to-owner map intertwining the
two onto projections and the prescribed partial mark lift, exactly as
needed for the incoming secondary owner in REP §4. -/
theorem rep_extend_intertwining_mark
    (P : X→ₗ[F] V) (Q : Y→ₗ[F] V)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q)
    (A : Submodule F V) (u : A→ₗ[F] X) (v : A→ₗ[F] Y)
    (hu : P.comp u=A.subtype) (hv : Q.comp v=A.subtype)
    (κ : LinearMap.ker P ≃ₗ[F] LinearMap.ker Q) :
    ∃ E : X≃ₗ[F] Y, Q.comp E.toLinearMap=P ∧ E.toLinearMap.comp u=v := by
  obtain ⟨S,hS,hSu⟩ := extend_marked_section P hP A u hu
  obtain ⟨T,hT,hTv⟩ := extend_marked_section Q hQ A v hv
  obtain ⟨L,hL,hLs⟩ := split_at_marked_section P S hS
  obtain ⟨R,hR,hRt⟩ := split_at_marked_section Q T hT
  let E := L.symm ≪≫ₗ (κ.prodCongr (LinearEquiv.refl F V)) ≪≫ₗ R
  refine ⟨E,?_ ,?_⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨⟨k,z⟩,rfl⟩ := L.surjective x
    change Q (R ((κ.prodCongr (LinearEquiv.refl F V)) (L.symm (L (k,z)))))=P (L (k,z))
    rw [L.symm_apply_apply]
    change Q (R (κ k,z))=P (L (k,z))
    rw [hR,hL]
  · apply LinearMap.ext
    intro a
    have hu' : S a.val=u a := DFunLike.congr_fun hSu a
    have hv' : T a.val=v a := DFunLike.congr_fun hTv a
    change E (u a)=v a
    rw [← hu',← hv',← hLs]
    change R (κ.prodCongr (LinearEquiv.refl F V) (L.symm (L (0,a.val))))=T a.val
    rw [L.symm_apply_apply]
    change R (κ 0,a.val)=T a.val
    rw [map_zero,hRt]

/-- The actual marked *subspaces*, not just maps on free indices,
are preserved. This is the NEAR12/REP §4 secondary owner's lifting
step after its two physical quotients and marked intersection are set. -/
theorem rep_incoming_label_frame
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F V]
    (P : X→ₗ[F] V) (Q : Y→ₗ[F] V)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q)
    (hdim : Module.finrank F X=Module.finrank F Y)
    (W : Submodule F X) (T : Submodule F Y) (e : W≃ₗ[F] T)
    (hW : Function.Injective (P.comp W.subtype))
    (he : Q.comp (T.subtype.comp e.toLinearMap)=P.comp W.subtype) :
    ∃ E : X≃ₗ[F] Y, Q.comp E.toLinearMap=P ∧
      (∀ w : W,E w.val=(e w).val) ∧ W.map E.toLinearMap=T := by
  let PW := P.comp W.subtype
  let A := LinearMap.range PW
  have hri : Function.Injective PW.rangeRestrict := by
    intro x y h
    exact hW (congrArg Subtype.val h)
  have hro : Function.Surjective PW.rangeRestrict := by
    intro z
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp z.property
    exact ⟨x,Subtype.ext hx⟩
  let f := LinearEquiv.ofBijective PW.rangeRestrict ⟨hri,hro⟩
  let u := W.subtype.comp f.symm.toLinearMap
  let v := (T.subtype.comp e.toLinearMap).comp f.symm.toLinearMap
  have hu : P.comp u=A.subtype := by
    apply LinearMap.ext
    intro x
    change (f (f.symm x)).val=x.val
    rw [f.apply_symm_apply]
  have hv : Q.comp v=A.subtype := by
    apply LinearMap.ext
    intro x
    change Q (e (f.symm x)).val=x.val
    have hx := DFunLike.congr_fun he (f.symm x)
    change Q (e (f.symm x)).val=(f (f.symm x)).val at hx
    exact hx.trans (congrArg Subtype.val (f.apply_symm_apply x))
  have hp := P.finrank_range_add_finrank_ker
  have hq := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hP,finrank_top] at hp
  rw [LinearMap.range_eq_top.mpr hQ,finrank_top] at hq
  let κ : LinearMap.ker P ≃ₗ[F] LinearMap.ker Q := LinearEquiv.ofFinrankEq _ _ (by omega)
  obtain ⟨E,hE,hm⟩ := rep_extend_intertwining_mark P Q hP hQ A u v hu hv κ
  have hmark (w : W) : E w.val=(e w).val := by
    have hw := DFunLike.congr_fun hm (f w)
    change E (f.symm (f w)).val=(e (f.symm (f w))).val at hw
    rwa [f.symm_apply_apply] at hw
  refine ⟨E,hE,hmark,?_⟩
  apply le_antisymm
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hy
    have hh := hmark ⟨w,hw⟩
    change E w=(e ⟨w,hw⟩).val at hh
    change E w∈T
    rw [hh]
    exact (e ⟨w,hw⟩).property
  · intro y hy
    obtain ⟨w,hw⟩ := e.surjective ⟨y,hy⟩
    exact Submodule.mem_map.mpr ⟨w.val,w.property,(hmark w).trans (congrArg Subtype.val hw)⟩

/-- Actual REP incidence in the ambient middle space. With Q the genuine
secondary receiver quotient, U the physical owner, T the marked full-target
intersection inside U, and Z=D_*W' annihilated in the source label space,
the same invertible basis realizes both marked incidence requirements. -/
theorem rep_simultaneous_raw_incidence
    {B : Type*} [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] [FiniteDimensional F X] [FiniteDimensional F V]
    (P : X→ₗ[F] V) (Q : B→ₗ[F] V) (U : Submodule F B)
    (hP : Function.Surjective P) (hQ : Function.Surjective (Q.comp U.subtype))
    (hdim : Module.finrank F X=Module.finrank F U)
    (W Z : Submodule F X) (T : Submodule F U) (e : W≃ₗ[F] T)
    (hW : Function.Injective (P.comp W.subtype)) (hZ : Z≤LinearMap.ker P)
    (he : (Q.comp U.subtype).comp (T.subtype.comp e.toLinearMap)=P.comp W.subtype) :
    ∃ E : X≃ₗ[F] U,
      Q.comp (U.subtype.comp E.toLinearMap)=P ∧
      W.map E.toLinearMap=T ∧
      Z.map (U.subtype.comp E.toLinearMap)≤U⊓LinearMap.ker Q := by
  obtain ⟨E,hE,_,hW'⟩ := rep_incoming_label_frame P (Q.comp U.subtype) hP hQ hdim W T e hW he
  have he' : Q.comp (U.subtype.comp E.toLinearMap)=P := by rw [← LinearMap.comp_assoc,hE]
  refine ⟨E,he',hW',?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
  refine ⟨(E x).property,LinearMap.mem_ker.mpr ?_⟩
  have hh := DFunLike.congr_fun he' x
  change Q (E x).val=P x at hh
  exact hh.trans (LinearMap.mem_ker.mp (hZ hx))

#print axioms rep_simultaneous_raw_incidence

#print axioms rep_incoming_label_frame

#print axioms extend_marked_section
#print axioms split_at_marked_section
#print axioms rep_extend_intertwining_mark
end
end RectangularH3.SmallWide.NearRep150
