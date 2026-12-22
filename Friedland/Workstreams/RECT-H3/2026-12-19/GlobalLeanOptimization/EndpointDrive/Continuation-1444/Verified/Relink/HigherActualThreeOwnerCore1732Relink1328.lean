import HigherActualThirdOwnerInitial1445Relink1328
import HigherActualInitialCoreLabels1226Relink1328

namespace RectangularH3.LowDeficit
open LinearMap Module RectangularH3.FiveCorePoles.Cotangent

/-- Assemble the original three-owner core in the actual quotient W.
The chosen kernel basis and the two private block gauges come from the
same L,R,M witness, with quotient-complement coordinates unchanged. -/
theorem higher_actual_three_owner_core1732
    {Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (L R M : Y →ₗ[ℂ] W)
    (hLR : Function.Injective (fun x : Y × Y => L x.1 + R x.2))
    (hLM : Function.Injective (fun x : Y × Y => L x.1 + M x.2))
    (hRM : Function.Injective (fun x : Y × Y => R x.1 + M x.2))
    (hOnto : Function.Surjective (fun x : Y × Y × Y => L x.1 + R x.2.1 + M x.2.2)) :
    let S := LinearMap.range L ⊔ LinearMap.range R
    let D := W ⧸ S
    ∃ (e : (((Y × Y) × D) ≃ₗ[ℂ] W)) (G : Bool ⊕ Unit → Y →ₗ[ℂ] W),
      (∀ y, G (.inl false) y = e ((y,0),0)) ∧
      (∀ y, G (.inl true) y = e ((0,y),0)) ∧
      G (.inr ()) = M ∧
      LinearMap.range (G (.inl false)) = LinearMap.range L ∧
      LinearMap.range (G (.inl true)) = LinearMap.range R ∧
      (∀ u v, S.mkQ u = S.mkQ v → (e.symm u).2 = (e.symm v).2) ∧
      Function.Surjective (higherRowSum G) ∧
      ∃ B : Basis (Fin (finrank ℂ (LinearMap.ker (S.mkQ.comp M)))) ℂ (LinearMap.ker (higherRowSum G)),
        ∀ j, ∃ (x : Bool ⊕ Unit → ℂ) (y : Y), (B j).val = thirdPureRow x y := by
  classical
  dsimp only
  let S := LinearMap.range L ⊔ LinearMap.range R
  let D := W ⧸ S
  let P := S.mkQ.comp M
  obtain ⟨e,hL,hR,hH⟩ := higher_actual_third_owner_initial1445 L R M hLR hLM hRM
  let HM := e.symm.toLinearMap.comp M
  obtain ⟨hP, hFirst, hSecond⟩ := hH HM rfl
  have hSurj : Function.Surjective P := by
    intro d
    obtain ⟨v,rfl⟩ := S.mkQ_surjective d
    obtain ⟨⟨x,y,z⟩,hz⟩ := hOnto v
    have hx : S.mkQ (L x) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      ((show LinearMap.range L ≤ S from le_sup_left) (LinearMap.mem_range_self L x))
    have hy : S.mkQ (R y) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
      ((show LinearMap.range R ≤ S from le_sup_right) (LinearMap.mem_range_self R y))
    refine ⟨z,?_⟩
    change S.mkQ (M z) = _
    rw [← hz,map_add,map_add,hx,hy,add_zero,zero_add]
  let H (i : Bool) : Y →ₗ[ℂ] Y :=
    ((if i then LinearMap.snd ℂ Y Y else LinearMap.fst ℂ Y Y).comp
      (LinearMap.fst ℂ (Y × Y) D)).comp HM
  have hHI (i : Bool) : Function.Injective ((H i).comp (LinearMap.ker P).subtype) := by
    cases i
    · exact hFirst
    · exact hSecond
  obtain ⟨F,hG0,B,hPure⟩ :=
    higher_actual_initial_core_labels1226 (V:=fun _ : Bool => Y) H P hSurj (fun _ => rfl) hHI
  let G0 : Bool ⊕ Unit → Y →ₗ[ℂ] ((Bool → Y) × D) := Sum.elim
    (fun i => ((LinearMap.single ℂ (fun _ : Bool => Y) i).comp (F i).toLinearMap).prod 0)
    (fun _ => (LinearMap.pi H).prod P)
  let swap : (Bool → Y) ≃ₗ[ℂ] (Y × Y) :=
    { toFun := fun p => (p false,p true)
      invFun := fun p i => if i then p.2 else p.1
      left_inv := fun p => funext fun i => by cases i <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let u := (swap.prodCongr (LinearEquiv.refl ℂ D)).trans e
  let G : Bool ⊕ Unit → Y →ₗ[ℂ] W := fun i => u.toLinearMap.comp (G0 i)
  let e' := (((F false).prodCongr (F true)).prodCongr (LinearEquiv.refl ℂ D)).trans e
  have hsum : higherRowSum G = u.toLinearMap.comp (higherRowSum G0) := by
    apply LinearMap.ext
    intro v
    simp [higherRowSum,G]
  have hker : LinearMap.ker (higherRowSum G) = LinearMap.ker (higherRowSum G0) := by
    ext v
    simp only [hsum,LinearMap.mem_ker,LinearMap.comp_apply,LinearEquiv.coe_coe]
    constructor
    · intro hv
      exact u.injective (hv.trans (map_zero u).symm)
    · intro hv
      rw [hv,map_zero]
  have hGF (y : Y) : G (.inl false) y = L (F false y) := by
    change e (((Pi.single false (F false y) : Bool → Y) false,
      (Pi.single false (F false y) : Bool → Y) true),0) = _
    simp [hL]
  have hGT (y : Y) : G (.inl true) y = R (F true y) := by
    change e (((Pi.single true (F true y) : Bool → Y) false,
      (Pi.single true (F true y) : Bool → Y) true),0) = _
    simp [hR]
  have hGM : G (.inr ()) = M := by
    apply LinearMap.ext
    intro y
    change e ((H false y,H true y),P y) = M y
    have hp : ((H false y,H true y),P y) = HM y :=
      Prod.ext (Prod.ext rfl rfl) (hP y).symm
    rw [hp]
    exact e.apply_symm_apply _
  have hproj (x y : W) (h : S.mkQ x = S.mkQ y) : (e.symm x).2=(e.symm y).2 := by
    have hd : x-y ∈ S :=
      (Submodule.Quotient.mk_eq_zero S).mp (by change S.mkQ (x-y)=0; rw [map_sub,h,sub_self])
    obtain ⟨a,⟨z,hz⟩,b,⟨t,ht⟩,hh⟩ := Submodule.mem_sup.mp hd
    have hDiff : e.symm (x-y) = ((z,t),0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      have hAdd : (((z,t),0) : (Y × Y) × D) = ((z,0),0)+((0,t),0) := by simp
      rw [hAdd,map_add,hL,hR,hz,ht,hh]
    rw [map_sub] at hDiff
    exact sub_eq_zero.mp (congrArg Prod.snd hDiff)
  refine ⟨e',G,?_,?_,hGM,?_,?_,hproj,?_,?_⟩
  · intro y
    rw [hGF]
    change L (F false y) = e ((F false y,F true 0),0)
    rw [map_zero,hL]
  · intro y
    rw [hGT]
    change R (F true y) = e ((F false 0,F true y),0)
    rw [map_zero,hR]
  · ext w
    change (∃ y, G (.inl false) y = w) ↔ ∃ y, L y = w
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨F false y,(hGF y).symm.trans hy⟩
    · rintro ⟨y,hy⟩
      refine ⟨(F false).symm y,?_⟩
      rw [hGF,(F false).apply_symm_apply,hy]
  · ext w
    change (∃ y, G (.inl true) y = w) ↔ ∃ y, R y = w
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨F true y,(hGT y).symm.trans hy⟩
    · rintro ⟨y,hy⟩
      refine ⟨(F true).symm y,?_⟩
      rw [hGT,(F true).apply_symm_apply,hy]
  · rw [hsum]
    exact u.surjective.comp hG0
  · let B' := B.map (LinearEquiv.ofEq _ _ hker.symm)
    exact ⟨B',fun j => by simpa only [B',Basis.map_apply,LinearEquiv.coe_ofEq_apply] using hPure j⟩

#print axioms higher_actual_three_owner_core1732
end RectangularH3.LowDeficit
