import FortyEightParentEval133

/-! Translate the exact cut bound from coefficient subspaces back to
the given subspaces of linear forms, preserving the actual product span. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
open Module Submodule
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
variable {n q A : ℕ}

def formCoeffs133 (f : Fin q → Dual K X) : (Fin q → K) →ₗ[K] Dual K X where
  toFun x := ∑ j, x j • f j
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

theorem formCoeffs_range133 (f : Fin q → Dual K X) :
    LinearMap.range (formCoeffs133 f) = span K (Set.range f) := by
  ext y
  exact (Submodule.mem_span_range_iff_exists_fun K).symm

theorem formCoeffs_injective133 (f : Fin q → Dual K X) (hf : LinearIndependent K f) :
    Function.Injective (formCoeffs133 f) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  exact funext (Fintype.linearIndependent_iff.mp hf _ hx)

theorem joint_row_independent133 {f : Fin n → Fin q → Dual K X} (h : JointPrefix133 A f)
    (hq : q ≤ A) (i : Fin n) :
    LinearIndependent K (f i) := by
  let e : Fin q ↪ Fin n × Fin q := ⟨fun j => (i,j),fun _ _ he => congrArg Prod.snd he⟩
  let S := Finset.univ.map e
  have hS : S.card ≤ A := by simpa [S] using hq
  have hi := h S hS
  let g : Fin q ↪ S := ⟨fun j => ⟨e j,Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩,
    by intro j k he; exact e.injective (congrArg (fun s : S => s.val) he)⟩
  have hh : LinearIndependent K (fun t : S => Function.uncurry f t.val) := hi
  exact hh.comp g g.injective

theorem formCut_finrank133 (f : Fin q → Dual K X) (hf : LinearIndependent K f)
    (D : Submodule K (Dual K X)) (hD : D ≤ span K (Set.range f)) :
    finrank K (D.comap (formCoeffs133 f)) = finrank K D := by
  let g : D.comap (formCoeffs133 f) →ₗ[K] D :=
    ((formCoeffs133 f).comp (D.comap (formCoeffs133 f)).subtype).codRestrict D
      (fun v => v.property)
  have hi : Function.Injective g := by
    intro x y h
    exact Subtype.ext (formCoeffs_injective133 f hf (congrArg (fun z : D => z.val) h))
  have hs : Function.Surjective g := by
    intro y
    have hy := hD y.property
    rw [← formCoeffs_range133] at hy
    obtain ⟨x,hx⟩ := hy
    refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
    change formCoeffs133 f x ∈ D
    rw [hx]
    exact y.property
  exact (LinearEquiv.ofBijective g ⟨hi,hs⟩).finrank_eq

def actualFormCutProducts133 (D : Fin n → Submodule K (Dual K X)) : Submodule K (X → K) :=
  span K (Set.range (fun (f : ∀ i, D i) (x : X) => ∏ i, (f i).val x))

theorem actualFormCut_eq133 (f : Fin n → Fin q → Dual K X)
    (D : Fin n → Submodule K (Dual K X)) (hD : ∀ i, D i ≤ span K (Set.range (f i))) :
    actualCutSpan133 (fun i j => (f i j : X → K)) (fun i => (D i).comap (formCoeffs133 (f i))) =
      actualFormCutProducts133 D := by
  unfold actualCutSpan133 actualFormCutProducts133
  congr 1
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    let d (i : Fin n) : D i := ⟨formCoeffs133 (f i) (x i).val,(x i).property⟩
    refine ⟨d,?_⟩
    funext u
    simp only [Finset.prod_apply,Finset.sum_apply,Pi.smul_apply,d,formCoeffs133,
      LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply]
  · rintro ⟨d,rfl⟩
    have hex (i : Fin n) : ∃ v : Fin q → K, formCoeffs133 (f i) v = (d i).val := by
      have h := hD i (d i).property
      rwa [←formCoeffs_range133] at h
    choose v hv using hex
    let x (i : Fin n) : (D i).comap (formCoeffs133 (f i)) := ⟨v i, by
      change formCoeffs133 (f i) (v i) ∈ D i
      rw [hv]; exact (d i).property⟩
    refine ⟨x,?_⟩
    funext u
    simp only [Finset.prod_apply,Finset.sum_apply,Pi.smul_apply]
    apply Finset.prod_congr rfl
    intro i _
    have he := congrArg (fun g : Dual K X => g u) (hv i)
    simpa only [x,formCoeffs133, LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
      LinearMap.smul_apply] using he

/-- Correlated-cut lower bound on the span of the actual products of
the actual cut forms. Only joint position of the original list and
inclusion of the cut spaces in their specified parent spaces are
given; no individual row or pivot condition remains. -/
theorem actual_form_cut_rank133 [Infinite K] {f : Fin (n+1) → Fin q → Dual K X}
    (h : JointPrefix133 A f) (hq : q ≤ A)
    (D : Fin (n+1) → Submodule K (Dual K X))
    (hD : ∀ i, D i ≤ span K (Set.range (f i))) :
    (lowChoices132 (n+1) q A).card ≤
      finrank K (actualFormCutProducts133 D) +
        (lowChoices132 n q A).card * ∑ i, (q - finrank K (D i)) := by
  have he (i : Fin (n+1)) : finrank K ((D i).comap (formCoeffs133 (f i))) = finrank K (D i) :=
    formCut_finrank133 (f i) (joint_row_independent133 h hq i) (D i) (hD i)
  have hf := joint_actual_correlated_cut_bound133 h (fun i => (D i).comap (formCoeffs133 (f i)))
  rw [actualFormCut_eq133 f D hD] at hf
  simpa only [he] using hf

#print axioms actual_form_cut_rank133
end
end RectangularH3.FortyEight
