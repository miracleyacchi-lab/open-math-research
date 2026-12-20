import SharedSpineAllEigenRadialsFixed
import SharedSpinePhysicalScalarCore

namespace RectangularH3.SharedSpine
open TensorProduct LinearMap Module
variable {Y D G : Type} [Fintype G] [DecidableEq G]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup D] [Module ℂ D]
noncomputable def scalarFirstLaterSplit :
    ((Option (Bool ⊕ G) → ℂ) ⊗[ℂ] Y) ≃ₗ[ℂ]
      ((Option Bool → Y) × (G → Y)) :=
  scalarPhysicalRows.trans
    { toFun := fun z => (fun i => z (i.map Sum.inl), fun g => z (some (.inr g)))
      invFun := fun z i => match i with
        | none => z.1 none
        | some (.inl b) => z.1 (some b)
        | some (.inr g) => z.2 g
      left_inv := by intro z; funext i; rcases i with _ | (b|g) <;> rfl
      right_inv := by
        intro z
        apply Prod.ext
        · funext i
          cases i <;> rfl
        · rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

noncomputable def scalarOldArray (F : Bool → Y →ₗ[ℂ] Y × D) :
    (Option Bool → Y) →ₗ[ℂ] Y × D :=
  (scalarTangentPreRaw (LinearMap.inl ℂ _ _) F).comp
    (scalarPhysicalRows (K := ℂ) (I := Bool) (Y := Y)).symm.toLinearMap

theorem scalar_append_eigen_rows_actual (F : Bool → Y →ₗ[ℂ] Y × D)
    (A : G → Y →ₗ[ℂ] Y) (P : Y →ₗ[ℂ] D)
    (z : (Option (Bool ⊕ G) → ℂ) ⊗[ℂ] Y) :
    scalarTangentPreRaw (LinearMap.inl ℂ _ _)
        (Sum.elim F fun g => (A g).prod P) z =
      ((scalarOldArray F).coprod (sharedLaterTarget A P)) (scalarFirstLaterSplit z) := by
  classical
  rw [scalar_physical_row_sum,Fintype.sum_option,Fintype.sum_sum_type]
  change _ = scalarOldArray F (fun i => scalarPhysicalRows z (i.map Sum.inl))
    + sharedLaterTarget A P (fun g => scalarPhysicalRows z (some (.inr g)))
  simp only [scalarOldArray,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  rw [scalar_physical_row_sum,Fintype.sum_option]
  simp only [LinearEquiv.apply_symm_apply,Option.elim_none,Option.elim_some,Option.map_none,
    Option.map_some,Sum.elim_inl,Sum.elim_inr,sharedLaterTarget,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply]
  abel

#print axioms scalar_append_eigen_rows_actual
omit [DecidableEq G] in
set_option maxHeartbeats 1100000 in
theorem scalar_append_eigen_factored_roster {J T : Type} [Fintype T]
    (F : Bool → Y →ₗ[ℂ] Y × D)
    (A₁ : Y →ₗ[ℂ] Y) (A : G → Y →ₗ[ℂ] Y) (P : Y →ₗ[ℂ] D)
    (hF : ∀ y, F false y = (A₁ y,P y))
    (b : G → Basis T ℂ Y) (μ : G → T → ℂ)
    (hb : ∀ g i, (A g-A₁) (b g i) = μ g i • b g i)
    (x : J → Option Bool → ℂ) (y : J → Y)
    (hSurj : Function.Surjective (scalarTangentPreRaw (LinearMap.inl ℂ _ _) F))
    (hi : LinearIndependent ℂ (fun j => x j ⊗ₜ[ℂ] y j))
    (hs : Submodule.span ℂ (Set.range (fun j => x j ⊗ₜ[ℂ] y j)) =
      (scalarTangentPreRaw (LinearMap.inl ℂ _ _) F).ker) :
    ∃ (X : J ⊕ (G × T) → Option (Bool ⊕ G) → ℂ) (Y' : J ⊕ (G × T) → Y),
      let Q := scalarTangentPreRaw (LinearMap.inl ℂ _ _)
        (Sum.elim F fun g => (A g).prod P)
      Function.Surjective Q ∧ LinearIndependent ℂ (fun j => X j ⊗ₜ[ℂ] Y' j) ∧
      Submodule.span ℂ (Set.range (fun j => X j ⊗ₜ[ℂ] Y' j)) = Q.ker := by
  classical
  let V := Option Bool → Y
  let w := scalarPhysicalRows (K := ℂ) (I := Bool) (Y := Y)
  let e := scalarFirstLaterSplit (G := G) (Y := Y)
  let Q := scalarTangentPreRaw (LinearMap.inl ℂ _ _)
    (Sum.elim F fun g => (A g).prod P)
  let i₀ : Y →ₗ[ℂ] V := LinearMap.single ℂ (fun _ : Option Bool => Y) none
  let i₁ : Y →ₗ[ℂ] V := LinearMap.single ℂ (fun _ : Option Bool => Y) (some false)
  let old := scalarOldArray F
  have h₀ (z : Y) : old (i₀ z) = (z,0) := by
    rw [show old (i₀ z) = scalarTangentPreRaw (LinearMap.inl ℂ _ _) F (w.symm (Pi.single none z)) from rfl,
      scalar_physical_row_sum]
    simp only [w,LinearEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single none]
    · simp
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi,map_zero]
    · simp
  have h₁ (z : Y) : old (i₁ z) = (A₁ z,P z) := by
    rw [show old (i₁ z) = scalarTangentPreRaw (LinearMap.inl ℂ _ _) F (w.symm (Pi.single (some false) z)) from rfl,
      scalar_physical_row_sum]
    simp only [w,LinearEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single (some false)]
    · simp [hF]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi,map_zero]
    · simp
  let X₀ (j : J) : Option (Bool ⊕ G) → ℂ := fun i => match i with
    | none => x j none
    | some (.inl b) => x j (some b)
    | some (.inr _) => 0
  let X₁ (t : G × T) : Option (Bool ⊕ G) → ℂ :=
    -Pi.single (some (.inl false)) 1 - μ t.1 t.2 • Pi.single none 1 +
      Pi.single (some (.inr t.1)) 1
  let u := fun j => w (x j ⊗ₜ[ℂ] y j)
  let v := fun t : G × T => (-i₁ (b t.1 t.2) - μ t.1 t.2 • i₀ (b t.1 t.2),
    (Pi.single t.1 (b t.1 t.2) : G → Y))
  have hu (j) : e (X₀ j ⊗ₜ[ℂ] y j) = (u j,0) := by
    apply Prod.ext
    · funext i
      change scalarPhysicalRows (X₀ j ⊗ₜ[ℂ] y j) (i.map Sum.inl) =
        scalarPhysicalRows (x j ⊗ₜ[ℂ] y j) i
      cases i <;> simp [X₀,scalar_physical_rows_tmul]
    · funext g
      change scalarPhysicalRows (X₀ j ⊗ₜ[ℂ] y j) (some (.inr g)) = 0
      simp [X₀,scalar_physical_rows_tmul]
  have hv (t : G × T) : e (X₁ t ⊗ₜ[ℂ] b t.1 t.2) = v t := by
    apply Prod.ext
    · funext i
      change scalarPhysicalRows (X₁ t ⊗ₜ[ℂ] b t.1 t.2) (i.map Sum.inl) =
        -(Pi.single (some false) (b t.1 t.2) : V) i -
          μ t.1 t.2 • (Pi.single (none : Option Bool) (b t.1 t.2) : V) i
      rcases i with _ | (_ | _) <;> simp [X₁,scalar_physical_rows_tmul]
    · funext g
      change scalarPhysicalRows (X₁ t ⊗ₜ[ℂ] b t.1 t.2) (some (.inr g)) = _
      by_cases hh : g = t.1
      · subst g; simp [X₁,v,scalar_physical_rows_tmul]
      · have hn : (some (Sum.inr g) : Option (Bool ⊕ G)) ≠ some (Sum.inr t.1) := by simpa using hh
        simp [X₁,v,scalar_physical_rows_tmul,Pi.single_eq_of_ne hh,Pi.single_eq_of_ne hn]
  let P' := old.coprod (sharedLaterTarget A P)
  have hQ (z) : Q z = P' (e z) := scalar_append_eigen_rows_actual F A P z
  have hker := shared_all_later_eigen_radials old i₀ i₁ A₁ A P h₀ h₁ b μ hb
  have hOld : Submodule.span ℂ (Set.range u) = old.ker := by
    change Submodule.span ℂ (Set.range (w.toLinearMap ∘ fun j => x j ⊗ₜ[ℂ] y j)) = _
    rw [Set.range_comp,←Submodule.map_span,hs]
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      change (scalarTangentPreRaw (LinearMap.inl ℂ _ _) F) z = 0 at hz
      change (scalarTangentPreRaw (LinearMap.inl ℂ _ _) F) (w.symm (w z)) = 0
      rwa [w.symm_apply_apply]
    · intro hz
      exact ⟨w.symm q,hz,w.apply_symm_apply q⟩
  let X := Sum.elim X₀ X₁
  let Y' := Sum.elim y (fun t : G × T => b t.1 t.2)
  have hread : (e.toLinearMap ∘ fun j => X j ⊗ₜ[ℂ] Y' j) =
      Sum.elim (fun j => (u j,0)) v := by
    funext j
    cases j with
    | inl j => exact hu j
    | inr t => exact hv t
  have hOldLI : LinearIndependent ℂ (fun j => (u j,(0 : G → Y))) :=
    hi.map' ((LinearMap.inl ℂ V (G → Y)).comp w.toLinearMap)
      (LinearMap.ker_eq_bot.mpr ((show Function.Injective (LinearMap.inl ℂ V (G → Y)) from fun _ _ h => congrArg Prod.fst h).comp w.injective))
  let p := LinearMap.snd ℂ V (G → Y)
  have hvb : p ∘ v = Pi.basis b ∘ (Equiv.sigmaEquivProd G T).symm := by
    funext t
    rcases t with ⟨g,i⟩
    simp [p,v,Pi.basis_apply]
  have hProj : LinearIndependent ℂ (p ∘ v) := by
    rw [hvb]
    exact (Pi.basis b).linearIndependent.comp _ (Equiv.sigmaEquivProd G T).symm.injective
  have hVLI : LinearIndependent ℂ v := hProj.of_comp p
  have hd : Disjoint (Submodule.span ℂ (Set.range (fun j => (u j,(0 : G → Y)))))
      (Submodule.span ℂ (Set.range v)) := by
    rw [Submodule.disjoint_def]
    intro z h1 h2
    have hz : p z = 0 := by
      refine Submodule.span_induction (fun q hq => ?_) (by simp) (fun q r _ _ hq hr => by simp [hq,hr])
        (fun c q _ hq => by simp [hq]) h1
      obtain ⟨j,rfl⟩ := hq
      rfl
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h2
    have hzero : (∑ i, a i • (p ∘ v) i) = 0 := by
      rw [← hz, ← ha, map_sum]
      simp only [map_smul,Function.comp_apply]
    have hA := Fintype.linearIndependent_iff.mp hProj a hzero
    rw [← ha]
    simp [hA]
  have hLI := hOldLI.sum_type hVLI hd
  have hS : Submodule.span ℂ (Set.range (Sum.elim (fun j => (u j,(0 : G → Y))) v)) = P'.ker := by
    rw [Set.Sum.elim_range, Submodule.span_union, hker, ← hOld, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨X,Y',?_,?_,?_⟩
  · intro z
    obtain ⟨u,hu⟩ := hSurj z
    refine ⟨e.symm (w u,0),?_⟩
    rw [hQ,e.apply_symm_apply]
    change old (w u) + sharedLaterTarget A P 0 = z
    simpa [old,scalarOldArray,w] using hu
  · rw [← hread] at hLI
    exact hLI.of_comp e.toLinearMap
  · have he : (Submodule.span ℂ (Set.range (fun j => X j ⊗ₜ[ℂ] Y' j))).map e.toLinearMap = P'.ker := by
      rw [Submodule.map_span,← Set.range_comp,hread,hS]
    have hE := congrArg (Submodule.comap e.toLinearMap) he
    have hbot : (e.toLinearMap).ker ≤
        Submodule.span ℂ (Set.range (fun j => X j ⊗ₜ[ℂ] Y' j)) := by simp
    rw [Submodule.comap_map_eq_self hbot] at hE
    rw [hE]
    ext z
    change P' (e z) = 0 ↔ Q z = 0
    rw [hQ]

#print axioms scalar_append_eigen_factored_roster
end RectangularH3.SharedSpine
