import CoreFanMotionSupport296

/-! Literal contact data on the physical conormal word. The border equations
test all of its true labelled forms, and the contact sum uses the original
pair tangent maps, not independently drawn contact vectors. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K : Type*} [Field K]
variable {R V W : Type*} {C : R → Type*} [Fintype R] [∀ i, Fintype (C i)]
  [AddCommGroup W] [Module K W]

/-- Evaluation against every marked form in the same word. -/
def wordTests132 {U : Type*} [AddCommGroup U] [Module K U]
    (B : (i : R) → C i → V → K) (f : Matrix ((i : R) × C i) Unit K)
    (e : (V → K) →ₗ[K] Module.Dual K W) (X : U →ₗ[K] W) : U →ₗ[K] (R → K) :=
  LinearMap.pi fun i => (e ((pairValues B f).col i)).comp X

/-- Every vector in the kernel of the literal test annihilates the
entire support, not just a replacement list of independent labels. -/
theorem word_test_iff132 {U : Type*} [AddCommGroup U] [Module K U]
    (B : (i : R) → C i → V → K) (f : Matrix ((i : R) × C i) Unit K)
    (e : (V → K) →ₗ[K] Module.Dual K W) (X : U →ₗ[K] W) (u : U) :
    wordTests132 B f e X u = 0 ↔
      ∀ p ∈ (Support131 B f).map e, (p : Module.Dual K W) (X u) = 0 := by
  classical
  have hsup : (Support131 B f).map e =
      Submodule.span K (Set.range fun i => e ((pairValues B f).col i)) := by
    rw [Support131,Matrix.range_mulVecLin,Submodule.map_span]
    congr 1
    exact (Set.range_comp e (pairValues B f).col).symm
  rw [hsup]
  constructor
  · intro hd p hp
    have hr : Submodule.span K (Set.range fun i => e ((pairValues B f).col i)) ≤
        LinearMap.ker (Module.Dual.eval K W (X u)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      exact congrFun hd i
    exact LinearMap.mem_ker.mp (hr hp)
  · intro h
    funext i
    exact h _ (Submodule.subset_span ⟨i,rfl⟩)

variable {U A : Type*} [AddCommGroup U] [Module K U] [AddCommGroup A] [Module K A]

/-- The bordered kernel eliminates the auxiliary multiplier; this is
the radical of the actual Hessian restricted to the kernel of D. -/
def actualBorder132 (D : U →ₗ[K] A) (H : U →ₗ[K] Module.Dual K U) :
    (U × Module.Dual K A) →ₗ[K] (A × Module.Dual K U) :=
  (D.comp (LinearMap.fst _ _ _)).prod
    (H.comp (LinearMap.fst _ _ _) - D.dualMap.comp (LinearMap.snd _ _ _))

theorem border_radical132 (D : U →ₗ[K] A) (H : U →ₗ[K] Module.Dual K U) (u : U) :
    (∃ v : Module.Dual K A, (u,v) ∈ LinearMap.ker (actualBorder132 D H)) ↔
      D u = 0 ∧ ∀ w : U, D w = 0 → H u w = 0 := by
  constructor
  · rintro ⟨v,hv⟩
    have hp := LinearMap.mem_ker.mp hv
    change (D u,H u-D.dualMap v)=(0,0) at hp
    have he := sub_eq_zero.mp (Prod.mk.inj hp).2
    refine ⟨(Prod.mk.inj hp).1,fun w hw => ?_⟩
    rw [he,LinearMap.dualMap_apply]
    change v (D w)=0
    rw [hw,map_zero]
  · rintro ⟨hu,hh⟩
    have hm : H u ∈ LinearMap.range D.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact (Submodule.mem_dualAnnihilator (H u)).mpr
        (fun w hw => hh w (LinearMap.mem_ker.mp hw))
    obtain ⟨v,hv⟩ := hm
    refine ⟨v,LinearMap.mem_ker.mpr ?_⟩
    change (D u,H u-D.dualMap v)=(0,0)
    rw [hu,hv,sub_self]

/-- The tangent image of the true contact radical for one marked pair. -/
def contactImage132 (D : U →ₗ[K] A) (H : U →ₗ[K] Module.Dual K U)
    (X : U →ₗ[K] W) : Submodule K W :=
  (LinearMap.ker (actualBorder132 D H)).map (X.comp (LinearMap.fst _ _ _))

/-- The original word support is contained in the actual outer contact
flag. The inclusion holds for each specialization of a physical arc;
no common-open or rank premise is needed for this identity. -/
theorem actual_word_le_outer_flag132
    (B : (i : R) → C i → V → K) (f : Matrix ((i : R) × C i) Unit K)
    (e : (V → K) →ₗ[K] Module.Dual K W) (X : U →ₗ[K] W)
    (H : U →ₗ[K] Module.Dual K U) :
    (Support131 B f).map e ≤
      (contactImage132 (wordTests132 B f e X) H X).dualAnnihilator := by
  intro p hp
  apply (Submodule.mem_dualAnnihilator p).mpr
  rintro z ⟨⟨u,v⟩,hv,rfl⟩
  exact (word_test_iff132 B f e X u).mp ((border_radical132 _ H u).mp ⟨v,hv⟩).1 p hp

variable {T : R → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]

/-- One common contact flag is built from the sum of the original projected
contact spaces; the same support annihilates every contact summand. -/
theorem actual_word_le_joint_contact_flag132
    (B : (i : R) → C i → V → K) (f : Matrix ((i : R) × C i) Unit K)
    (e : (V → K) →ₗ[K] Module.Dual K W) (X : ∀ i, T i →ₗ[K] W)
    (H : ∀ i, T i →ₗ[K] Module.Dual K (T i)) :
    (Support131 B f).map e ≤
      (⨆ i, contactImage132 (wordTests132 B f e (X i)) (H i) (X i)).dualAnnihilator := by
  rw [Submodule.dualAnnihilator_iSup_eq]
  exact le_iInf fun i => actual_word_le_outer_flag132 B f e (X i) (H i)

/-- Directly usable along a genuine fixed-pair arc: Hessians can be the
actual linear reads of the same labelled conormal, with no choice of
a separate contact-plane family. -/
theorem actual_arc_le_joint_contact_flag132
    (B : (i : R) → C i → V → K)
    (N : Matrix ((i : R) × C i) Unit K[X]) (d : K[X])
    (e : (V → K) →ₗ[K] Module.Dual K W) (X : ∀ i, T i →ₗ[K] W)
    (hess : ∀ i, Module.Dual K W →ₗ[K] (T i →ₗ[K] Module.Dual K (T i))) :
    ∀ t : K, let f := (d.eval t)⁻¹ • atParam N t
      (Support131 B f).map e ≤
        (⨆ i, contactImage132 (wordTests132 B f e (X i))
          (hess i (e ((pairValues B f).col i))) (X i)).dualAnnihilator := by
  intro t f
  exact actual_word_le_joint_contact_flag132 B f e X
    (fun i => hess i (e ((pairValues B f).col i)))

#print axioms border_radical132
#print axioms word_test_iff132
#print axioms actual_arc_le_joint_contact_flag132
end
end RectangularH3.Projective.MotionLift
