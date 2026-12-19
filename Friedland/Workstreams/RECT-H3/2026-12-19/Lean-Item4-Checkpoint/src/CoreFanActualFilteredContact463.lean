import CoreFanSubsetContact461
import CoreFanContactLocalRelabel462

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

def actualFilteredContact463
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (U : Finset (Fin r)) :
    Submodule ℂ (Fin a × Fin b → ℂ) :=
  (⨆ i : U, (ker ((extendedBorder308 inc word i.val).map (eval x)).mulVecLin).map
    ((contactImagePoly300 i.val).map (eval (x ∘ inc))).mulVecLin) ⊔ rawRadialSpan313 (x ∘ inc)

theorem actual_filtered_contact_read463
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (U : Finset (Fin r)) :
    ((ker ((extendedStack308 inc word).map (eval x)).mulVecLin).map
      (((filteredContactRows461 U).map (rename inc)).map (eval x)).mulVecLin) =
      actualFilteredContact463 inc word x U := by
  have hm : ((filteredContactRows461 (a:=a) (b:=b) (c:=c) U).map
      (rename inc)).map (eval x) = (filteredContactRows461 U).map (eval (x ∘ inc)) := by
    ext i j
    simp [Matrix.map_apply,eval_rename]
  rw [hm,extendedStack_eval308,filtered_contact_space_eq461]
  unfold filteredContactSpace461 actualFilteredContact463
  simp only [extendedBorder_eval308]

theorem actual_filtered_contact_rank_open463
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ)
    (U : Finset (Fin r)) :
    ∃ n, Generic (fun x => finrank ℂ (actualFilteredContact463 inc word x U)=n) := by
  obtain ⟨_,n,_,_,h⟩ := fan_border_and_projected_rank_open306
    (extendedStack308 inc word) ((filteredContactRows461 U).map (rename inc))
  refine ⟨n,h.mono (fun x hx => ?_)⟩
  rw [← actual_filtered_contact_read463]
  exact hx.2

theorem actual_filtered_contact_relabel463 {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c) (U V : Finset (Fin r)) (π : Equiv.Perm (Fin r))
    (hπ : ∀ i, i∈U ↔ π i∈V) (x : Arm293 a b c r ⊕ J → ℂ)
    (hx : eval x (fanRawPolyDen307 e)≠0) :
    actualFilteredContact463 Sum.inl (fanRawWord307 e) (x ∘ fanRawWordPerm308 π) U =
      actualFilteredContact463 Sum.inl (fanRawWord307 e) x V := by
  classical
  let S (i : Fin r) := (ker ((extendedBorder308 Sum.inl (fanRawWord307 e) i).map (eval x)).mulVecLin).map
    ((contactImagePoly300 i).map (eval (x ∘ Sum.inl))).mulVecLin
  let S' (i : Fin r) := (ker ((extendedBorder308 Sum.inl (fanRawWord307 e) i).map
    (eval (x ∘ fanRawWordPerm308 π))).mulVecLin).map
    ((contactImagePoly300 i).map (eval ((x ∘ fanRawWordPerm308 π) ∘ Sum.inl))).mulVecLin
  have hLocal (i) : S' i=S (π i) := by
    obtain ⟨hb,hc⟩ := actual_local_contact_relabel462 e π x hx i
    simp only [S',S,hb,hc]
  have hS : (⨆ i : U, S' i.val)=⨆ j : V, S j.val := by
    apply le_antisymm
    · apply iSup_le
      intro i
      rw [hLocal]
      exact le_iSup (fun j : V => S j.val) ⟨π i.val,(hπ i.val).mp i.property⟩
    · apply iSup_le
      intro j
      have hj : π.symm j.val∈U := (hπ _).mpr (by simp)
      have hh := le_iSup (fun i : U => S' i.val) ⟨π.symm j.val,hj⟩
      simpa only [hLocal,Equiv.apply_symm_apply] using hh
  change (⨆ i : U, S' i.val) ⊔ rawRadialSpan313 ((x ∘ fanRawWordPerm308 π) ∘ Sum.inl) =
    (⨆ j : V, S j.val) ⊔ rawRadialSpan313 (x ∘ Sum.inl)
  rw [hS,actual_radial_relabel462]

#print axioms actual_filtered_contact_rank_open463
#print axioms actual_filtered_contact_relabel463
end
end RectangularH3.FortyEight.SmallWide
