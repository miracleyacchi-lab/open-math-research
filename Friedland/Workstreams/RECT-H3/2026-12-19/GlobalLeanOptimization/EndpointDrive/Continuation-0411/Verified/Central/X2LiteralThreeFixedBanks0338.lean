import X2PaperAmbientReceiver0225
import X2JointFrameAvoidance0245
namespace RectangularH3.X2
open Module Submodule Matrix MvPolynomial LinearMap
variable {K : Type} [Field K] [Infinite K]

/-- Install three genuinely fixed physical planes into their original
ambient labels without replacing any of them by a different witness. -/
theorem x2_literal_three_fixed_banks0338 {G : Type} [DecidableEq G]
    {b : ℕ} (m : G→ℕ) (j i g : G) (hji:j≠i) (hjg:j≠g) (hig:i≠g)
    (hm : ∀v,m v≤b) (Uj Ui Ug : Submodule K (Fin b→K))
    (hdj : finrank K Uj=m j) (hdi : finrank K Ui=m i) (hdg : finrank K Ug=m g) :
    ∃ x : (Σ v : G,Fin b × Fin (m v))→K,
      let U v := ((x2LiteralOwnerMatrix0225 (m:=m) (b:=b) v).map (eval x)).mulVecLin.range
      (∀v,finrank K (U v)=m v) ∧ U j=Uj ∧ U i=Ui ∧ U g=Ug := by
  classical
  let H := Fin b→K
  have hH : finrank K H=b := (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_fin _)
  have hExists (v : G) : ∃ V : Submodule K H,finrank K V=m v := by
    obtain ⟨V,_,hV,_⟩ := extend_prescribed_intersections_0245 (⊥ : Submodule K H)
      (fun _ : Unit => (⊥ : Submodule K H)) (m v) (by
        intro k
        change finrank K ↥((⊥ : Submodule K H) ⊔ ⊥)+m v≤finrank K H
        rw [sup_bot_eq,finrank_bot,zero_add,hH]
        exact hm v)
    exact ⟨V,by simpa only [finrank_bot,zero_add] using hV⟩
  choose V₀ hV₀ using hExists
  let U v := if v=j then Uj else if v=i then Ui else if v=g then Ug else V₀ v
  have hj : U j=Uj := by unfold U; rw [if_pos rfl]
  have hi : U i=Ui := by unfold U; rw [if_neg (Ne.symm hji),if_pos rfl]
  have hg : U g=Ug := by unfold U; rw [if_neg (Ne.symm hjg),if_neg (Ne.symm hig),if_pos rfl]
  have hDim (v : G) : finrank K (U v)=m v := by
    by_cases hj':v=j
    · subst v; rw [hj]; exact hdj
    by_cases hi':v=i
    · subst v; rw [hi]; exact hdi
    by_cases hg':v=g
    · subst v; rw [hg]; exact hdg
    have h : U v=V₀ v := by unfold U; rw [if_neg hj',if_neg hi',if_neg hg']
    rw [h]
    exact hV₀ v
  obtain ⟨x,hx⟩ := x2_ambient_literal_read0225 U hDim
  refine ⟨x,?_,(hx j).trans hj,(hx i).trans hi,(hx g).trans hg⟩
  intro v
  change finrank K ((x2LiteralOwnerMatrix0225 (m:=m) (b:=b) v).map (eval x)).mulVecLin.range=_
  rw [hx]
  exact hDim v
#print axioms x2_literal_three_fixed_banks0338
end RectangularH3.X2
