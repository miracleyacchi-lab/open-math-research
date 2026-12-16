import PaperSmallSlotDominance65
namespace RectangularH3.Paper.SmallSeam
noncomputable def complementRestriction (ψ : SpaceC →ₗ[ℂ] SlotC) : SlotC →ₗ[ℂ] SlotC :=
  ψ.comp (seedFrame.toLinearMap.comp (LinearMap.inr ℂ CoreC SlotC))

theorem scalar_chart_normalize (ψ : SpaceC →ₗ[ℂ] SlotC)
    (T : SlotC ≃ₗ[ℂ] SlotC) (hT : ∀ w, ψ (seedFrame (0,w))=T w)
    (hmarks : ∀ i, ψ (markedPoint i)=0) :
    T.symm.toLinearMap.comp ψ = evalPsi (fun j => T.symm (ψ (seedPoint j))) := by
  let N := T.symm.toLinearMap.comp ψ
  let r : Moves := fun j => N (seedPoint j)
  change N=evalPsi r
  have hb (i : Fin 26) :
      N (seedFrame (Pi.single i 1,0))=evalPsi r (seedFrame (Pi.single i 1,0)) := by
    refine Fin.addCases (m:=6) (n:=20) ?_ ?_ i
    · intro a
      change T.symm (ψ (markedPoint a))=evalPsi r (markedPoint a)
      rw [hmarks,map_zero,evalPsi_mark]
    · intro j
      change N (seedPoint j)=evalPsi r (seedPoint j)
      exact (eval_seed r j).symm
  let F := (N.comp seedFrame.toLinearMap).comp (LinearMap.inl ℂ CoreC SlotC)
  let H := ((evalPsi r).comp seedFrame.toLinearMap).comp (LinearMap.inl ℂ CoreC SlotC)
  have he : F=H := by
    apply LinearMap.pi_ext
    intro i a
    have hs : Pi.single i a=a • (Pi.single i 1 : CoreC) := by
      funext k
      by_cases hik : k=i <;> simp [hik]
    rw [hs,map_smul,map_smul]
    exact congrArg (fun v : SlotC => a • v) (hb i)
  have hleft (u : CoreC) : N (seedFrame (u,0))=evalPsi r (seedFrame (u,0)) :=
    LinearMap.congr_fun he u
  have hright (w : SlotC) : N (seedFrame (0,w))=evalPsi r (seedFrame (0,w)) := by
    change T.symm (ψ (seedFrame (0,w)))=_
    rw [hT,T.symm_apply_apply,evalPsi_complement]
  apply LinearMap.ext
  intro x
  obtain ⟨⟨u,w⟩,rfl⟩ := seedFrame.surjective x
  have hs : (u,w)=(u,0)+(0,w) := by simp
  rw [hs, map_add, map_add, map_add, hleft, hright]

theorem scalar_chart_of_invertible_complement (ψ : SpaceC →ₗ[ℂ] SlotC)
    (hT : Function.Bijective (complementRestriction ψ))
    (hmarks : ∀ i, ψ (markedPoint i)=0) :
    ∃ (T : SlotC ≃ₗ[ℂ] SlotC) (r : Moves), T.toLinearMap.comp (evalPsi r)=ψ := by
  let T := LinearEquiv.ofBijective (complementRestriction ψ) hT
  have h := scalar_chart_normalize ψ T (fun w => rfl) hmarks
  refine ⟨T,fun j => T.symm (ψ (seedPoint j)),?_⟩
  apply LinearMap.ext
  intro q
  have hq := LinearMap.congr_fun h q
  change T.symm (ψ q)=evalPsi (fun j => T.symm (ψ (seedPoint j))) q at hq
  change T (evalPsi (fun j => T.symm (ψ (seedPoint j))) q)=ψ q
  rw [←hq,T.apply_symm_apply]
#print axioms scalar_chart_normalize
#print axioms scalar_chart_of_invertible_complement
end RectangularH3.Paper.SmallSeam
