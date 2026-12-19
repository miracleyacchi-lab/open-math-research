import ElevenRestrictedSubmersion

namespace RectangularH3.ElevenCore

open Filter Set

theorem restricted_polynomial_graph_fiber
    {U A B C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace A] [CompleteSpace B]
    (f : U → A) (N : U → B) (P : U → C)
    (mul : B →L[ℂ] C →L[ℂ] B)
    (x : U) (D : U →L[ℂ] A) (M : U →L[ℂ] B)
    (R : U →L[ℂ] C)
    (hf : f x = 0) (hn : N x = 0)
    (hD : HasStrictFDerivAt f D x)
    (hM : HasStrictFDerivAt N M x)
    (hR : HasStrictFDerivAt P R x)
    (hs : Function.Surjective (D.prod M))
    (S : Set U) (hS : S ∈ 𝓝 x) :
    {L : B | ∃ u ∈ S, f u = 0 ∧ N u = mul L (P u)} ∈ 𝓝 (0 : B) := by
  let p := ContinuousLinearMap.fst ℂ U B
  let q := ContinuousLinearMap.snd ℂ U B
  have hd : HasStrictFDerivAt (fun z : U × B => f z.1)
      (D.comp p) (x,0) := hD.comp _ p.hasStrictFDerivAt
  have hm : HasStrictFDerivAt (fun z : U × B => N z.1)
      (M.comp p) (x,0) := hM.comp _ p.hasStrictFDerivAt
  have hr : HasStrictFDerivAt (fun z : U × B => P z.1)
      (R.comp p) (x,0) := hR.comp _ p.hasStrictFDerivAt
  have hmul := (mul.hasStrictFDerivAt.comp (x,0) q.hasStrictFDerivAt).clm_apply hr
  let E : B →L[ℂ] A × B :=
    (0 : B →L[ℂ] A).prod (-(mul.flip (P x)))
  have hj : HasStrictFDerivAt
      (fun z : U × B => (f z.1, N z.1 - mul z.2 (P z.1)))
      ((D.prod M).comp p + E.comp q) (x,0) := by
    convert hd.prodMk (hm.sub hmul) using 1
    ext z <;> simp [E,p,q,ContinuousLinearMap.comp_apply]
  have hw : Prod.fst ⁻¹' S ∈ 𝓝 (x,(0 : B)) :=
    continuous_fst.continuousAt.preimage_mem_nhds hS
  have hh := restricted_parameterized_fiber
    (fun z : U × B => (f z.1,N z.1 - mul z.2 (P z.1)))
    x (D.prod M) E (by simp [hf,hn]) hj hs _ hw
  apply Filter.mem_of_superset hh
  rintro L ⟨u,hu,he⟩
  exact ⟨u,hu,congrArg Prod.fst he,sub_eq_zero.mp (congrArg Prod.snd he)⟩

theorem graph_fiber_meets_dense
    {B : Type*} [TopologicalSpace B] [Zero B]
    (realizable G : Set B) (hr : realizable ∈ 𝓝 (0 : B))
    (hg : Dense G) : (realizable ∩ G).Nonempty := by
  obtain ⟨O,hO,hopen,hzero⟩ := mem_nhds_iff.mp hr
  obtain ⟨z,hzO,hzG⟩ := hg.inter_open_nonempty O hopen ⟨0,hzero⟩
  exact ⟨z,hO hzO,hzG⟩

#print axioms restricted_polynomial_graph_fiber
#print axioms graph_fiber_meets_dense
/-- The joint derivative is onto if the incidence derivative is onto
and the marked derivative is onto on its kernel. This is the exact
interface needed by the restricted graph fiber theorem. -/
theorem joint_derivative_surjective_of_kernel
    {U A B : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (D : U →L[ℂ] A) (M : U →L[ℂ] B)
    (hD : Function.Surjective D)
    (hM : Function.Surjective
      (M.toLinearMap.domRestrict D.toLinearMap.ker)) :
    Function.Surjective (D.prod M) := by
  rintro ⟨a,b⟩
  obtain ⟨u,hu⟩ := hD a
  obtain ⟨v,hv⟩ := hM (b - M u)
  have hvD : D v.val = 0 := v.property
  have hvM : M v.val = b - M u := hv
  refine ⟨u + v.val, ?_⟩
  apply Prod.ext
  · change D (u + v.val) = a
    rw [map_add,hu,hvD,add_zero]
  · change M (u + v.val) = b
    rw [map_add,hvM]
    abel

/-- Obtain the graph realization neighborhood from the incidence
derivative and the marked derivative restricted to its kernel. -/
theorem restricted_graph_fiber_of_kernel
    {U A B C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace A] [CompleteSpace B]
    (f : U → A) (N : U → B) (P : U → C)
    (mul : B →L[ℂ] C →L[ℂ] B)
    (x : U) (D : U →L[ℂ] A) (M : U →L[ℂ] B)
    (R : U →L[ℂ] C)
    (hf : f x = 0) (hn : N x = 0)
    (hD : HasStrictFDerivAt f D x)
    (hM : HasStrictFDerivAt N M x)
    (hR : HasStrictFDerivAt P R x)
    (hd : Function.Surjective D)
    (hm : Function.Surjective
      (M.toLinearMap.domRestrict D.toLinearMap.ker))
    (S : Set U) (hS : S ∈ 𝓝 x) :
    {L : B | ∃ u ∈ S, f u = 0 ∧ N u = mul L (P u)} ∈ 𝓝 (0 : B) := by
  exact restricted_polynomial_graph_fiber f N P mul x D M R
    hf hn hD hM hR (joint_derivative_surjective_of_kernel D M hd hm) S hS

/-- Apply the graph fiber theorem using the restricted tangent condition
rather than requiring a second independent joint-surjectivity proof. -/
theorem restricted_graph_fiber_of_kernel
    {U A B C : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    [CompleteSpace A] [CompleteSpace B]
    (f : U → A) (N : U → B) (P : U → C)
    (mul : B →L[ℂ] C →L[ℂ] B)
    (x : U) (D : U →L[ℂ] A) (M : U →L[ℂ] B)
    (R : U →L[ℂ] C)
    (hf : f x = 0) (hn : N x = 0)
    (hD : HasStrictFDerivAt f D x)
    (hM : HasStrictFDerivAt N M x)
    (hR : HasStrictFDerivAt P R x)
    (hsD : Function.Surjective D)
    (hsM : Function.Surjective
      (M.toLinearMap.domRestrict D.toLinearMap.ker))
    (S : Set U) (hS : S ∈ 𝓝 x) :
    {L : B | ∃ u ∈ S, f u = 0 ∧ N u = mul L (P u)} ∈ 𝓝 (0 : B) := by
  exact restricted_polynomial_graph_fiber f N P mul x D M R
    hf hn hD hM hR (joint_derivative_surjective_of_kernel D M hsD hsM) S hS

/-- In the incidence chart with an independently varying quotient map,
the quotient-map variation alone supplies every incidence value. -/
theorem incidence_evaluation_surjective
    {J X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    (p : J → X) (hp : LinearIndependent ℂ p) :
    Function.Surjective (fun Q : X →ₗ[ℂ] V => fun j => Q (p j)) := by
  classical
  intro w
  let b := Module.Basis.sumExtend hp
  let Q := b.constr ℂ (Sum.elim w (fun _ => 0))
  refine ⟨Q, ?_⟩
  funext j
  have hj : b (Sum.inl j) = p j := by simp [b]
  rw [← hj]
  simp [Q]

/-- Adding product-factor variations does not destroy incidence
surjectivity, since these variations may be set to zero. -/
theorem incidence_chart_derivative_surjective
    {J X V Z : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z]
    (p : J → X) (hp : LinearIndependent ℂ p)
    (T : Z →ₗ[ℂ] (J → V)) :
    Function.Surjective
      (fun z : (X →ₗ[ℂ] V) × Z => fun j => z.1 (p j) + T z.2 j) := by
  intro w
  obtain ⟨Q,hQ⟩ := incidence_evaluation_surjective (V := V) p hp w
  refine ⟨(Q,0), ?_⟩
  funext j
  simpa using congrFun hQ j

/-- Independent incidence products allow arbitrary first-order incidence
values by varying the quotient map alone. -/
theorem incidence_evaluation_surjective
    {J W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (p : J → W) (hp : LinearIndependent ℂ p) :
    Function.Surjective (fun Q : W →ₗ[ℂ] V => fun j => Q (p j)) := by
  classical
  intro v
  let b := Module.Basis.sumExtend hp
  let Q := b.constr ℂ (Sum.elim v (fun _ => 0))
  refine ⟨Q, ?_⟩
  funext j
  have hj : b (Sum.inl j) = p j := by simp [b]
  rw [← hj]
  simp [Q]

/-- Surjectivity of the incidence derivative with independent quotient
variation. The product variation can be set to zero. -/
theorem incidence_joint_variation_surjective
    {J W V T : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup T] [Module ℂ T]
    (p : J → W) (hp : LinearIndependent ℂ p)
    (E : T →ₗ[ℂ] (J → V)) :
    Function.Surjective
      (fun z : (W →ₗ[ℂ] V) × T => fun j => z.1 (p j) + E z.2 j) := by
  intro v
  obtain ⟨Q,hQ⟩ := incidence_evaluation_surjective p hp v
  refine ⟨(Q,0), ?_⟩
  simpa using hQ

/-- Incidence evaluation is onto when the product vectors are independent.
The quotient-map variation alone supplies every prescribed derivative. -/
theorem incidence_evaluation_surjective
    {J W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (p : J → W) (hp : LinearIndependent ℂ p) :
    Function.Surjective (fun Q : W →ₗ[ℂ] V => fun j => Q (p j)) := by
  classical
  intro v
  let b := Module.Basis.sumExtend hp
  let Q := b.constr ℂ (Sum.elim v (fun _ => 0))
  refine ⟨Q, ?_⟩
  funext j
  have hj : b (Sum.inl j) = p j := by simp [b]
  rw [← hj]
  simp [Q]

/-- The full incidence derivative includes independent quotient-map
variation and arbitrary product-coordinate variation. -/
theorem incidence_derivative_surjective
    {J W V Z : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z]
    (p : J → W) (hp : LinearIndependent ℂ p)
    (T : Z →ₗ[ℂ] (J → V)) :
    Function.Surjective (fun q : (W →ₗ[ℂ] V) × Z =>
      fun j => q.1 (p j) + T q.2 j) := by
  intro v
  obtain ⟨Q,hQ⟩ := incidence_evaluation_surjective p hp v
  refine ⟨(Q,0), ?_⟩
  funext j
  simpa using congrFun hQ j

end RectangularH3.ElevenCore
