import OuterNearSourceChart

namespace RectangularH3.PaperOuter44.Receiver
open Matrix MvPolynomial RectangularH3.Packet
noncomputable section
variable {I W K : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable {M : ℕ}

/-- Feed a literal one-group collision witness into the common source
chart, with the actual zero-sum charge, actual slope/velocity, and the
chosen columns of the single middle quotient. -/
theorem near_literal_chart_local
    (e : NearSites I W ↪ Fin M) (q : CollisionIndex I W ↪ K)
    (j₀ : Fin M) :
    ∃ x : NearSourceParam (Fin M) W K → ℂ,
      Function.Injective (eval x ∘ nearSourceSlope) ∧
      (nearGroupBlock (literalSites e).evaluation q
        (eval x ∘ nearSourceSlope) (eval x ∘ nearSourceSpeed)
        (fun u => eval x ∘ nearSourceCharge j₀ u)
        (fun k => eval x ∘ nearSourceProjection k)).det ≠ 0 := by
  obtain ⟨s,v,t,c₀,ε,hs,_,hse,hsp,hve,hvp,hd⟩ := near_literal_slope_witness e
  let S := literalSites e
  let β : Fin M ↪ Fin M := Function.Embedding.refl _
  let Q := literalProbe e β
  let w := collisionWeight S
  let Y₀ : CollisionIndex I W → Fin M → ℂ := fun c j => Q (axis j) c
  let Y : K → Fin M → ℂ := Function.extend q Y₀ 0
  have hY (c : CollisionIndex I W) : Y (q c)=Y₀ c := q.injective.extend_apply _ _ _
  have hw (u : W) : ∑ j,w u j = 0 := by
    simpa only [w,smul_eq_mul,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_self]
      using collision_weight_sum S u (fun _ => (1:ℂ))
  let x := nearSourceAssignment s v w Y
  obtain ⟨hs',hv',hw',hY'⟩ := near_source_chart_realizes j₀ s v w Y hw
  refine ⟨x,?_,?_⟩
  · rw [show eval x ∘ nearSourceSlope=s from hs']
    exact hs
  · rw [show eval x ∘ nearSourceSlope=s from hs',
        show eval x ∘ nearSourceSpeed=v from hv']
    simp_rw [show ∀ u, eval x ∘ nearSourceCharge j₀ u = w u from hw',
      show ∀ k, eval x ∘ nearSourceProjection k = Y k from hY']
    have hMat : nearGroupBlock S.evaluation q s v w Y =
        collisionReadback S axis id s v Q := by
      apply Matrix.ext
      intro r c
      rcases r with i|⟨u,i⟩
      · exact congrFun (hY c) (S.evaluation i)
      · simp only [nearGroupBlock,collisionReadback,Matrix.of_apply,
          collisionPhysical,id_eq,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,hY,Y₀,w]
    rw [hMat,collision_readback_eq S axis id s v Q t c₀ ε]
    · exact hd
    · intro i
      exact literal_probe_selected e β (.inl i)
    · intro u i
      exact literal_probe_selected e β (.inr (u,i))
    · exact literal_probe_anchor e β
    · exact hse
    · exact hsp
    · exact hve
    · exact hvp

#print axioms near_literal_chart_local
end
end RectangularH3.PaperOuter44.Receiver
