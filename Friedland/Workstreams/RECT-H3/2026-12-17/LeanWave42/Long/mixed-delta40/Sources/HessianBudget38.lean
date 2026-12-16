import FlagJets34

/-! A movement tested by selected labels can spend each dimension
only once. Its independent outside effects and the actual old flag
layer are charged against exactly the same selected-label budget. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section

section
variable {X Z W : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

theorem effect_descent38 (A : X →ₗ[ℂ] Z) (F : X →ₗ[ℂ] W)
    (h : LinearMap.ker A ≤ LinearMap.ker F) :
    ∃ G : Z →ₗ[ℂ] W, ∀ x, G (A x) = F x := by
  let a := (LinearMap.ker A).liftQ A le_rfl
  let f := (LinearMap.ker A).liftQ F h
  have ha : LinearMap.ker a = ⊥ := Submodule.ker_liftQ_eq_bot' _ _ rfl
  refine ⟨f.comp a.leftInverse,?_⟩
  intro x
  change f (a.leftInverse (a ((LinearMap.ker A).mkQ x))) = _
  rw [LinearMap.leftInverse_apply_of_inj ha]
  rfl
end

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {r : ℕ} {ι : Type} [Fintype ι]

theorem effect_budget38 (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (Y : Fin r → V) (hY : ∀ i, Y i ∈ S)
    (e : ι → Fin r) (he : Submodule.span ℂ (Set.range (Y ∘ e)) = S)
    (F : (V →ₗ[ℂ] (V ⧸ S)) →ₗ[ℂ] W) (hF : ∀ D, respects34 S T D → F D = 0)
    (B : Submodule ℂ W) (hB : ∀ x ∈ B, ∃ D, F D = x ∧
      ∀ j, D (Y (e j)) ∈ (T (e j)).map S.mkQ) :
    finrank ℂ B + finrank ℂ (layer34 S T Y ⊤) ≤
      (∑ i, finrank ℂ (T i ⊓ S : Submodule ℂ V)) +
      ∑ j, finrank ℂ ((T (e j)).map S.mkQ) := by
  let A : (V →ₗ[ℂ] (V ⧸ S)) →ₗ[ℂ] (ι → (V ⧸ S)) :=
    { toFun := fun D j => D (Y (e j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hA : LinearMap.ker A ≤ LinearMap.ker F := by
    intro D hD
    have hk : S ≤ LinearMap.ker D := by
      apply he.ge.trans
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp hD) j)
    apply LinearMap.mem_ker.mpr
    apply hF
    intro i y hy
    rw [LinearMap.mem_ker.mp (hk hy.2)]
    exact Submodule.zero_mem _
  obtain ⟨G,hG⟩ := effect_descent38 A F hA
  let U := fun j => (T (e j)).map S.mkQ
  let inc : (∀ j, U j) →ₗ[ℂ] (ι → (V ⧸ S)) :=
    LinearMap.pi fun j => (U j).subtype.comp (LinearMap.proj j)
  let g := G.comp inc
  have hBg : B ≤ LinearMap.range g := by
    intro x hx
    obtain ⟨D,hd,hm⟩ := hB x hx
    exact ⟨fun j => ⟨D (Y (e j)),hm j⟩,(hG D).trans hd⟩
  let L₀ := layer34 S T Y ⊤
  let f : L₀ →ₗ[ℂ] (∀ j, U j) := LinearMap.pi fun j =>
    (S.mkQ.comp ((LinearMap.proj (e j)).comp L₀.subtype)).codRestrict _
      (fun v => ⟨_,v.property.1 _,rfl⟩)
  have hfg : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨D,hD,hd⟩ := v.property.2.2
    have heq : inc (f v) = A D := funext fun j => (hd (e j)).symm
    apply LinearMap.mem_ker.mpr
    change G (inc (f v)) = 0
    rw [heq,hG,hF D hD]
  let K := LinearMap.ker f
  have hsmall (v : K) : v.val.val ∈ layer34 S T Y ⊥ := by
    refine ⟨v.val.property.1,?_,v.val.property.2.2⟩
    obtain ⟨D,_,hd⟩ := v.val.property.2.2
    have hk : S ≤ LinearMap.ker D := by
      apply he.ge.trans
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change D (Y (e j)) = 0
      rw [hd]
      exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp v.property) j)
    intro i
    rw [← hd,LinearMap.mem_ker.mp (hk (hY i))]
    exact Submodule.zero_mem _
  let p := (L₀.subtype.comp K.subtype).codRestrict _ hsmall
  have hp : Function.Injective p := by
    intro v w hw
    have hh := congrArg Subtype.val hw
    exact Subtype.ext (Subtype.ext hh)
  have hK := (LinearMap.finrank_le_finrank_of_injective hp).trans (base_layer34 S T Y)
  have hr := g.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype] at hr
  have hgg := (Nat.add_le_add (Submodule.finrank_mono hBg)
    (Submodule.finrank_mono hfg)).trans_eq hr
  change finrank ℂ B + finrank ℂ L₀ ≤ _
  rw [← f.finrank_range_add_finrank_ker]
  exact le_trans (Nat.le_of_eq (show finrank ℂ B + (finrank ℂ (LinearMap.range f) + finrank ℂ (LinearMap.ker f)) = finrank ℂ K + (finrank ℂ B + finrank ℂ (LinearMap.range f)) by unfold K;ac_rfl))
    (Nat.add_le_add hK hgg)

theorem product_budget38 {σ : Type} [Fintype σ] {Z : σ → Type}
    [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)] [∀ j, FiniteDimensional ℂ (Z j)]
    (S : Submodule ℂ V) (T : Fin r → Submodule ℂ V)
    (Y : Fin r → V) (hY : ∀ i, Y i ∈ S)
    (e : ι → Fin r) (he : Submodule.span ℂ (Set.range (Y ∘ e)) = S)
    (F : (V →ₗ[ℂ] (V ⧸ S)) →ₗ[ℂ] (∀ j, Z j)) (hF : ∀ D, respects34 S T D → F D = 0)
    (R : ∀ j, Submodule ℂ (Z j))
    (hB : ∀ x : ∀ j, R j, ∃ D, (∀ j, F D j = (x j).val) ∧
      ∀ j, D (Y (e j)) ∈ (T (e j)).map S.mkQ) :
    (∑ j, finrank ℂ (R j)) + finrank ℂ (layer34 S T Y ⊤) ≤
      (∑ i, finrank ℂ (T i ⊓ S : Submodule ℂ V)) +
      ∑ j, finrank ℂ ((T (e j)).map S.mkQ) := by
  let inc : (∀ j, R j) →ₗ[ℂ] (∀ j, Z j) :=
    LinearMap.pi fun j => (R j).subtype.comp (LinearMap.proj j)
  have hi : Function.Injective inc := by
    intro x y h
    funext j
    exact Subtype.ext (congrFun h j)
  have h₁ := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective inc.rangeRestrict from fun _ _ h =>
      hi (congrArg Subtype.val h))
  rw [finrank_pi_fintype] at h₁
  apply le_trans (Nat.add_le_add_right h₁ _)
  apply effect_budget38 S T Y hY e he F hF
  rintro _ ⟨x,rfl⟩
  obtain ⟨D,hD,hm⟩ := hB x
  exact ⟨D,funext hD,hm⟩

#print axioms effect_descent38
#print axioms effect_budget38
#print axioms product_budget38
end
end RectangularH3.FortyEight
