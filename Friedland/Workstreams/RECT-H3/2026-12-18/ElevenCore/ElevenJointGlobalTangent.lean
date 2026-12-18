import ElevenGlobalTangentTransport

namespace RectangularH3.ElevenCore

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem concrete_global_joint_tangent
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (hs : Function.Surjective ((concreteIncidence typ x).prod
      (concreteMarkedDifferential typ x))) :
    ∀ c : _, ∀ L : ∀ i : Fin 6,
      (∀ s, Fin (blockWidth (typ s)) → ℂ) →ₗ[ℂ]
        (∀ t, ConcreteQuotient typ x t ⧸ concreteMarkedSpace typ x t i),
      ∃ d, concreteIncidence typ x d = c ∧
        ∀ i, assembleTangent
          (fun s t => concreteMarkedDifferential typ x d s t i) = L i := by
  classical
  intro c L
  choose M hM using fun i => assembleTangent_surjective
    (A := fun s => Fin (blockWidth (typ s)) → ℂ)
    (W := fun t => ConcreteQuotient typ x t ⧸ concreteMarkedSpace typ x t i)
    (L i)
  obtain ⟨d,hd⟩ := hs (c,fun s t i => M i s t)
  have hc := congrArg Prod.fst hd
  have hm := congrArg Prod.snd hd
  refine ⟨d,hc,?_⟩
  intro i
  have he : (fun s t => concreteMarkedDifferential typ x d s t i) = M i := by
    funext s t
    exact congrFun (congrFun (congrFun hm s) t) i
  rw [he,hM i]

#print axioms concrete_global_joint_tangent

end RectangularH3.ElevenCore
