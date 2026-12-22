import ThirdG9NativeOrderedEdges1034
import ThirdG8OriginalStarPlacement0245

namespace RectangularH3.ThirdG9
noncomputable section

/-- The actual remaining fibres over the literal owner map, including the
ordinary receiver remainder, have width at most the native t. -/
theorem g9_native_ordinary_width1207 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (hs : s≤t) (ht : 0<t)
    (S : Finset (Fin R)) (part : ℕ → Fin c)
    (hRead : ∀ x : Fin S.card, part x.val=
      g9NativePhysicalOwners0331 hR hc
        (g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S x).val)
    (sel : ℕ → Prop) (p : Fin c) :
    (g8ActualFibreSelections0134 (s:=S.card) part sel p).length≤t := by
  classical
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let e := g9NativeMarkEquiv0331 u s v t R hR
  let label (i : {i : Fin S.card // part i.val=p}) := e.symm (ord i.val).val
  let f (i : {i : Fin S.card // part i.val=p}) : Fin t :=
    ⟨g9NativeOrder0331 (label i),by
      cases h : label i with
      | inl j => exact ht
      | inr j =>
        rcases j with j|⟨d,j⟩
        · exact j.isLt.trans_le hs
        · exact j.isLt⟩
  have hOwner (i : {i : Fin S.card // part i.val=p}) :
      g9NativeOwner0331 hc (label i)=p := (hRead i.val).symm.trans i.property
  have hInj : Function.Injective f := by
    intro i j h
    have hw := congrArg Fin.val h
    change g9NativeOrder0331 (label i)=g9NativeOrder0331 (label j) at hw
    have ho := (g9_native_owner_eq_iff0331 hc (label i) (label j)).mp
      ((hOwner i).trans (hOwner j).symm)
    have hEq : label i=label j := by
      generalize hi : label i=p' at hw ho ⊢
      generalize hj : label j=q' at hw ho ⊢
      rcases p' with p'|p'|⟨p',w⟩ <;> rcases q' with q'|q'|⟨q',z⟩
      all_goals first
        | exact ho.elim
        | exact congrArg Sum.inl ho
        | exact congrArg (fun k => Sum.inr (Sum.inl k)) (Fin.ext hw)
        | exact congrArg (fun k => Sum.inr (Sum.inr k)) (Prod.ext ho (Fin.ext hw))
    exact Subtype.ext (ord.injective (Subtype.ext (e.symm.injective hEq)))
  let fClassical : Fintype {i : Fin S.card // part i.val=p} :=
    @Subtype.fintype (Fin S.card) (fun i => part i.val=p) (fun _ => Classical.propDecidable _) _
  have hc' := @Fintype.card_le_of_injective _ _ fClassical _ f hInj
  rw [Fintype.card_fin] at hc'
  simpa only [g8ActualFibreSelections0134,List.length_ofFn] using hc'

end
end RectangularH3.ThirdG9
