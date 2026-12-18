import ElevenFlexibleSlotDensity

namespace RectangularH3.ElevenCore

/-- Dense prescriptions pull back along a continuous linear evaluation
with a continuous linear right inverse. The correction preserves the
unprescribed complement. -/
theorem dense_prescription_pullback
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) (R : Y →L[ℂ] X)
    (hr : ∀ y, L (R y) = y)
    (S : Set Y) (hd : Dense S) :
    Dense {x : X | L x ∈ S} := by
  intro x
  let g : Y → X := fun y => x + R (y - L x)
  have hg : Continuous g :=
    continuous_const.add (R.continuous.comp (continuous_id.sub continuous_const))
  have hx : L x ∈ closure S := hd (L x)
  have hm : g (L x) ∈ closure (g '' S) :=
    hg.image_closure_subset_closure_image S ⟨L x, hx, rfl⟩
  have he : g (L x) = x := by simp [g]
  rw [he] at hm
  apply closure_mono _ hm
  rintro _ ⟨y, hy, rfl⟩
  change L (g y) ∈ S
  simpa [g, map_add, hr, add_sub_cancel] using hy

/-- If realizability depends only on the prescribed values, dense
prescriptions imply dense realizable maps. -/
theorem dense_realizations_of_prescriptions
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : X →L[ℂ] Y) (R : Y →L[ℂ] X)
    (hr : ∀ y, L (R y) = y)
    (S : Set Y) (hd : Dense S) (T : Set X)
    (hreal : ∀ x, L x ∈ S → x ∈ T) :
    Dense T :=
  (dense_prescription_pullback L R hr S hd).mono hreal

/-- Prescribe the nonmarked basis values while killing all marked
basis vectors. This is the algebraic right inverse of evaluation. -/
def markedBasisExtension
    {M N X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (M ⊕ N) ℂ X) (w : N → V) : X →ₗ[ℂ] V :=
  b.constr ℂ (Sum.elim (fun _ => 0) w)

theorem markedBasisExtension_mark
    {M N X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (M ⊕ N) ℂ X) (w : N → V) (i : M) :
    markedBasisExtension b w (b (Sum.inl i)) = 0 := by
  simp [markedBasisExtension]

theorem markedBasisExtension_value
    {M N X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (M ⊕ N) ℂ X) (w : N → V) (i : N) :
    markedBasisExtension b w (b (Sum.inr i)) = w i := by
  simp [markedBasisExtension]

/-- The extension is linear in the prescribed values. -/
def markedBasisRightInverse
    {M N X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (M ⊕ N) ℂ X) :
    (N → V) →ₗ[ℂ] (X →ₗ[ℂ] V) where
  toFun := markedBasisExtension b
  map_add' u v := by
    apply b.ext
    intro i
    cases i <;> simp [markedBasisExtension]
  map_smul' c u := by
    apply b.ext
    intro i
    cases i <;> simp [markedBasisExtension]

/-- Extend the prescription to the entire scalar domain, assigning zero
to the marked vectors and the complementary basis vectors. -/
theorem ambient_marked_prescription
    {M N I X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ((M ⊕ N) ⊕ I) ℂ X) :
    ∃ R : (N → V) →ₗ[ℂ] (X →ₗ[ℂ] V),
      (∀ w i, R w (b (Sum.inl (Sum.inl i))) = 0) ∧
      (∀ w i, R w (b (Sum.inl (Sum.inr i))) = w i) ∧
      (∀ w i, R w (b (Sum.inr i)) = 0) := by
  classical
  let R : (N → V) →ₗ[ℂ] (X →ₗ[ℂ] V) :=
    { toFun := fun w => b.constr ℂ
        (Sum.elim (Sum.elim (fun _ => 0) w) (fun _ => 0))
      map_add' := by
        intro u v
        apply b.ext
        intro i
        rcases i with (i | i)
        · cases i <;> simp
        · simp
      map_smul' := by
        intro c u
        apply b.ext
        intro i
        rcases i with (i | i)
        · cases i <;> simp
        · simp }
  refine ⟨R, ?_, ?_, ?_⟩
  · intro w i
    simp [R]
  · intro w i
    simp [R]
  · intro w i
    simp [R]

/-- The actual independent marked and nonmarked products suffice:
no complementary basis needs to be supplied by the caller. -/
theorem independent_marked_prescription
    {M N X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    (m : M → X) (p : N → X)
    (h : LinearIndependent ℂ (Sum.elim m p)) :
    ∃ R : (N → V) →ₗ[ℂ] (X →ₗ[ℂ] V),
      (∀ w i, R w (m i) = 0) ∧
      (∀ w i, R w (p i) = w i) := by
  classical
  let b := Basis.sumExtend h
  have hb : ∀ i, b (Sum.inl i) = Sum.elim m p i := by
    intro i
    simp [b]
  obtain ⟨R,hm,hp,_⟩ := ambient_marked_prescription
    (M := M) (N := N) (V := V) b
  refine ⟨R, ?_, ?_⟩
  · intro w i
    have he : b (Sum.inl (Sum.inl i)) = m i := hb _
    rw [← he]
    exact hm w i
  · intro w i
    have he : b (Sum.inl (Sum.inr i)) = p i := hb _
    rw [← he]
    exact hp w i

/-- Finite-dimensional evaluation on independent products admits a
continuous linear correction, with all marked values fixed. -/
theorem independent_marked_continuous_prescription
    {M N X V : Type*} [Fintype N]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (m : M → X) (p : N → X)
    (h : LinearIndependent ℂ (Sum.elim m p)) :
    ∃ R : (N → V) →L[ℂ] (X →L[ℂ] V),
      (∀ w i, R w (m i) = 0) ∧
      (∀ w i, R w (p i) = w i) := by
  classical
  obtain ⟨R,hm,hp⟩ := independent_marked_prescription (V := V) m p h
  let C : (X →ₗ[ℂ] V) →ₗ[ℂ] (X →L[ℂ] V) :=
    { toFun := fun f => ⟨f, f.continuous_of_finiteDimensional⟩
      map_add' := by intro f g; ext x; rfl
      map_smul' := by intro c f; ext x; rfl }
  let T := C.comp R
  refine ⟨⟨T, T.continuous_of_finiteDimensional⟩, ?_, ?_⟩
  · intro w i
    exact hm w i
  · intro w i
    exact hp w i

/-- Dense prescribed values give dense maps in the subspace killing
the marked products. Evaluation and correction both stay in that subspace. -/
theorem dense_marked_product_prescriptions
    {M N X V : Type*} [Fintype N]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (m : M → X) (p : N → X)
    (h : LinearIndependent ℂ (Sum.elim m p))
    (S : Set (N → V)) (hd : Dense S) :
    let K : Submodule ℂ (X →L[ℂ] V) :=
      { carrier := {f | ∀ i, f (m i) = 0}
        zero_mem' := by simp
        add_mem' := by intro f g hf hg i; simp [hf i, hg i]
        smul_mem' := by intro c f hf i; simp [hf i] }
    Dense {f : K | (fun i => (f : X →L[ℂ] V) (p i)) ∈ S} := by
  classical
  dsimp only
  obtain ⟨R,hm,hp⟩ := independent_marked_continuous_prescription (V := V) m p h
  intro f
  let e : N → V := fun i => f.val (p i)
  let g := fun w : N → V =>
    (⟨f.val + R (w - e), by
      intro i
      change f.val (m i) + R (w - e) (m i) = 0
      rw [f.property i, hm, add_zero]⟩ : _)
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    exact continuous_const.add (R.continuous.comp (continuous_id.sub continuous_const))
  have he : g e = f := by
    apply Subtype.ext
    simp [g]
  have hc := hg.image_closure_subset_closure_image S
    (show e ∈ closure S from hd e)
  rw [he] at hc
  apply closure_mono _ hc
  rintro _ ⟨w,hw,rfl⟩
  have hev : (fun i => (g w).val (p i)) = w := by
    funext i
    change f.val (p i) + R (w - e) (p i) = w i
    rw [hp]
    change e i + (w i - e i) = w i
    abel
  simpa only [Set.mem_setOf_eq, hev] using hw

/-- Apply joint four-slot density directly to the marked-zero
evaluation space. The slot family is chosen before the scalar values. -/
theorem dense_four_slot_marked_maps
    {X Y V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (m : Fin 6 → X) (p : Fin 47 → X)
    (h : LinearIndependent ℂ (Sum.elim m p))
    (F : Fin 4 → Y →ₗ[ℂ] V) (G : Fin 47 → Y →ₗ[ℂ] V)
    (hF : (⨆ i, (F i).range) = ⊤)
    (S : Set (Fin 47 → Fin 4 → Y)) (hS : Dense S) :
    let K : Submodule ℂ (X →L[ℂ] V) :=
      { carrier := {f | ∀ i, f (m i) = 0}
        zero_mem' := by simp
        add_mem' := by intro f g hf hg i; simp [hf i, hg i]
        smul_mem' := by intro c f hf i; simp [hf i] }
    ∃ lam : ℂ, lam ≠ 0 ∧
      Dense {f : K | ∃ v ∈ S, ∀ j,
        fourRowSum (fun i => G j + lam • F i) (v j) =
          (f : X →L[ℂ] V) (p j)} := by
  classical
  dsimp only
  obtain ⟨lam,hlam,hd⟩ := joint_lifting_dense_prescriptions F G hF S hS
  refine ⟨lam,hlam,?_⟩
  let W : Set (Fin 47 → V) := {c | ∃ v ∈ S,
    (fun j => fourRowSum (fun i => G j + lam • F i) (v j)) = c}
  have hW : Dense W := hd
  apply (dense_marked_product_prescriptions m p h W hW).mono
  intro f hf
  obtain ⟨v,hv,he⟩ := hf
  exact ⟨v,hv,fun j => congrFun he j⟩

/-- Capacity supplies the independent slots required by the concrete
prescribed kernel construction, on a dense set of marked-zero maps. -/
theorem dense_independent_four_slot_maps
    {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (b : ℕ) (hb : 70 ≤ b) (r : Fin 47 → Fin 3)
    (hcap : ∀ s : Fin 3,
      (Finset.univ.filter (fun k : Fin 47 => r k = s)).card ≤ (b - 6) / 4)
    (m : Fin 6 → X) (p : Fin 47 → X)
    (h : LinearIndependent ℂ (Sum.elim m p))
    (F : Fin 4 → (Fin (b - 6) → ℂ) →ₗ[ℂ] V)
    (H : Fin 47 → (Fin (b - 6) → ℂ) →ₗ[ℂ] V)
    (hF : (⨆ i, (F i).range) = ⊤) :
    let K : Submodule ℂ (X →L[ℂ] V) :=
      { carrier := {f | ∀ i, f (m i) = 0}
        zero_mem' := by simp
        add_mem' := by intro f g hf hg i; simp [hf i, hg i]
        smul_mem' := by intro c f hf i; simp [hf i] }
    ∃ lam : ℂ, lam ≠ 0 ∧
      Dense {f : K | ∃ v : Fin 47 → Fin 4 → Fin (b - 6) → ℂ,
        (∀ s : Fin 3, LinearIndependent ℂ
          (fun q : FlexibleRowSlots r s => v q.val.1 q.val.2)) ∧
        ∀ j, fourRowSum (fun i => H j + lam • F i) (v j) =
          (f : X →L[ℂ] V) (p j)} := by
  classical
  dsimp only
  obtain ⟨lam,hlam,hd⟩ :=
    eleven_flexible_dense_prescriptions b hb r hcap F H hF
  refine ⟨lam,hlam,?_⟩
  apply (dense_marked_product_prescriptions m p h _ hd).mono
  intro f hf
  obtain ⟨v,hv,he⟩ := hf
  exact ⟨v,hv,fun j => congrFun he j⟩

end RectangularH3.ElevenCore
