import SharedSpineFullMultibatchLeading
namespace RectangularH3.SharedSpine
open Module LinearMap
theorem fullMultibatch_direct_three_onto
    {K Y V W X : Type} [Field K] [AddCommGroup Y] [Module K Y]
    [Fintype V] [Fintype W] [Fintype X]
    (r : V → Dual K Y) (p : W → Dual K Y) (q : X → Dual K Y)
    (hr : LinearIndependent K r) (hp : LinearIndependent K p) (hq : LinearIndependent K q)
    (hrq : Disjoint (Submodule.span K (Set.range r)) (Submodule.span K (Set.range q)))
    (hrqp : Disjoint (Submodule.span K (Set.range (Sum.elim r q)))
      (Submodule.span K (Set.range p))) :
    Function.Surjective ((LinearMap.pi r).prod ((LinearMap.pi p).prod (LinearMap.pi q))) := by
  classical
  have h := fullMultibatch_joint_evaluation_surj (Sum.elim (Sum.elim r q) p)
    ((hr.sum_type hq hrq).sum_type hp hrqp)
  rintro ⟨u,v,w⟩
  obtain ⟨z,hz⟩ := h (Sum.elim (Sum.elim u w) v)
  exact ⟨z,Prod.ext (funext fun i => congrFun hz (Sum.inl (Sum.inl i)))
    (Prod.ext (funext fun i => congrFun hz (Sum.inr i))
      (funext fun i => congrFun hz (Sum.inl (Sum.inr i))))⟩

theorem fullMultibatch_direct_two_onto
    {K Y V W : Type} [Field K] [AddCommGroup Y] [Module K Y]
    [Fintype V] [Fintype W]
    (r : V → Dual K Y) (p : W → Dual K Y)
    (hr : LinearIndependent K r) (hp : LinearIndependent K p)
    (hrp : Disjoint (Submodule.span K (Set.range r)) (Submodule.span K (Set.range p))) :
    Function.Surjective ((LinearMap.pi r).prod (LinearMap.pi p)) := by
  classical
  have h := fullMultibatch_joint_evaluation_surj (Sum.elim r p) (hr.sum_type hp hrp)
  rintro ⟨u,v⟩
  obtain ⟨z,hz⟩ := h (Sum.elim u v)
  exact ⟨z,Prod.ext (funext fun i => congrFun hz (Sum.inl i))
    (funext fun i => congrFun hz (Sum.inr i))⟩

#print axioms fullMultibatch_direct_three_onto
#print axioms fullMultibatch_direct_two_onto
end RectangularH3.SharedSpine
