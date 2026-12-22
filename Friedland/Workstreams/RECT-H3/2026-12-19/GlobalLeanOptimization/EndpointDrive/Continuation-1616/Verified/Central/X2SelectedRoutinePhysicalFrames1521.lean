import X2ActualExtraColumnShear1444
import X2ActualNormalizedReceiver0203

namespace RectangularH3.X2
variable {K G I₀ I : Type*} [Field K]
variable {B Q T : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [DecidableEq (Sigma (fun u => Q u⊕T u))]

/-- Global dependent family of physical owner frames for one receiver.
The second projection is the SAME P on all owners. Only selected
routine columns are replaced; every basic-supported vector and every
unselected ordinary or marked column is unchanged as a physical vector.
No full-basic rank is assumed on an owner without a selected routine. -/
theorem selected_extra_physical_frames1521
    (U : G → Submodule K (I₀→K))
    (P : (I₀→K) →ₗ[K] (I→K))
    (Ψ : ∀ u,(Site0203 B Q T u→K) ≃ₗ[K] U u)
    (s : Finset (Sigma (fun u => Q u⊕T u))) (y : s→I→K)
    (hB : ∀ u, (∃ q : Q u⊕T u,(⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∈s) →
      Function.Surjective (fun x : B u→K => P (Ψ u (Sum.elim x (fun _ : Q u⊕T u=>0))))) :
    ∃ Ψ' : ∀ u,(Site0203 B Q T u→K) ≃ₗ[K] U u,
      (∀ u x, (∀ e : Q u⊕T u,x (.inr e)=0) → Ψ' u x = Ψ u x) ∧
      (∀ u (q : Q u⊕T u), (⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∉s →
        Ψ' u (Pi.basisFun K (Site0203 B Q T u) (.inr q)) =
        Ψ u (Pi.basisFun K (Site0203 B Q T u) (.inr q))) ∧
      ∀ l : s, P (Ψ' l.val.1 (Pi.basisFun K (Site0203 B Q T l.val.1) (.inr l.val.2))) = y l := by
  classical
  let selected (u : G) (e : Q u⊕T u) : Prop := (⟨u,e⟩ : Sigma (fun u => Q u⊕T u))∈s
  let old (u : G) (e : Q u⊕T u) := P (Ψ u (Pi.basisFun K (Site0203 B Q T u) (.inr e)))
  let target (u : G) (q : Q u⊕T u) : I→K :=
    if h : (⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∈s then y ⟨⟨u,q⟩,h⟩ else old u q
  let keep (u : G) : Finset (Q u⊕T u) := Finset.univ.filter (fun e => ¬selected u e)
  have hOld (u : G) (e : Q u⊕T u) (he : e∈keep u) : target u e=old u e := by
    have h : ¬selected u e := (Finset.mem_filter.mp he).2
    exact dif_neg h
  have hChoice (u : G) : ∃ P' : (Site0203 B Q T u→K) ≃ₗ[K] U u,
      (∀ x, (∀ e : Q u⊕T u,x (.inr e)=0) → P' x = Ψ u x) ∧
      (∀ e ∈ keep u, P' (Pi.basisFun K (Site0203 B Q T u) (.inr e)) =
        Ψ u (Pi.basisFun K (Site0203 B Q T u) (.inr e))) ∧
      ∀ e, P (P' (Pi.basisFun K (Site0203 B Q T u) (.inr e))) = target u e := by
    by_cases h : ∃ q : Q u⊕T u,(⟨u,q⟩ : Sigma (fun u => Q u⊕T u))∈s
    · exact actual_unused_extra_column_shear1444 (U u) P (Ψ u)
        (hB u h) (keep u) (target u) (hOld u)
    · refine ⟨Ψ u,fun _ _ => rfl,fun _ _ => rfl,?_⟩
      intro e
      have hn : ¬selected u e := fun he => h ⟨e,he⟩
      exact (hOld u e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)).symm
  choose Ψ' hBasic hKeep hProj using hChoice
  refine ⟨Ψ',hBasic,?_,?_⟩
  · intro u q hq
    exact hKeep u q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)
  · rintro ⟨⟨u,q⟩,h⟩
    exact (hProj u q).trans (dif_pos h)

#print axioms selected_extra_physical_frames1521
end RectangularH3.X2
