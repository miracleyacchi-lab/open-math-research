import CoreFanRealizedWordChargeReadout554
namespace RectangularH3.Projective.MotionLift
open LinearMap Module
noncomputable section
theorem radial_quotient_motion_rank563 {K U M : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup M] [Module K M]
    (Z W : Submodule K M) (d : U →ₗ[K] (Z →ₗ[K] M ⧸ Z))
    (h : ∀ u z, ∃ y ∈ W, d u z = Z.mkQ y) :
    let Q := Z.comap W.subtype
    let j : (W ⧸ Q) →ₗ[K] M ⧸ Z := Q.mapQ Z W.subtype le_rfl
    ∃ d' : U →ₗ[K] (Z →ₗ[K] W ⧸ Q),
      (∀ u z, j (d' u z)=d u z) ∧ finrank K (range d')=finrank K (range d) := by
  dsimp only
  let Q := Z.comap W.subtype
  let j : (W ⧸ Q) →ₗ[K] M ⧸ Z := Q.mapQ Z W.subtype le_rfl
  have hj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    change ker (Q.mapQ Z W.subtype le_rfl)=⊥
    rw [Submodule.ker_mapQ]
    apply le_antisymm _ bot_le
    rw [Submodule.map_le_iff_le_comap]
    exact (Submodule.ker_mkQ Q).symm.le
  let E := LinearEquiv.ofInjective j hj
  let F (u : U) : Z →ₗ[K] W ⧸ Q :=
    E.symm.toLinearMap.comp ((d u).codRestrict (range j) (fun z => by
      obtain ⟨y,hy,he⟩ := h u z
      exact ⟨Q.mkQ ⟨y,hy⟩,he.symm⟩))
  have hF (u z) : j (F u z)=d u z := by
    exact congrArg Subtype.val (E.apply_symm_apply _)
  let d' : U →ₗ[K] (Z →ₗ[K] W ⧸ Q) :=
    { toFun := F
      map_add' := fun u v => by ext z; apply hj; simp only [LinearMap.add_apply,map_add,hF]
      map_smul' := fun k u => by ext z; apply hj; simp only [RingHom.id_apply,LinearMap.smul_apply,map_smul,hF] }
  let L : (Z →ₗ[K] W ⧸ Q) →ₗ[K] (Z →ₗ[K] M ⧸ Z) :=
    { toFun := fun g => j.comp g
      map_add' := fun _ _ => by ext z; simp
      map_smul' := fun _ _ => by ext z; simp }
  have hL : Function.Injective L := by
    intro a b hab
    exact LinearMap.ext fun z => hj (LinearMap.congr_fun hab z)
  have hComp : L.comp d'=d := by
    apply LinearMap.ext
    intro u
    exact LinearMap.ext (hF u)
  let Lr := L.domRestrict (range d')
  have hLr : range Lr=range d := by
    rw [show Lr = L.domRestrict (range d') from rfl,LinearMap.range_domRestrict,← LinearMap.range_comp,hComp]
  refine ⟨d',hF,?_⟩
  rw [← hLr]
  exact (LinearMap.finrank_range_of_inj (f:=Lr) (hL.comp Subtype.val_injective)).symm
#print axioms radial_quotient_motion_rank563
end
end RectangularH3.Projective.MotionLift
