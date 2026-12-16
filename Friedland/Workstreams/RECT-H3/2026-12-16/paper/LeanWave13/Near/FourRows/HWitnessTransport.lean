import HWitnessOdd

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {P Q : Type*} [Fintype P] [Fintype Q]

def sharedRename (e : P ≃ Q) : SharedVar P ≃ SharedVar Q :=
  Equiv.sumCongr (Equiv.prodCongr e e) (Equiv.optionCongr e)

private theorem rel_eq (e : P ≃ Q) (w : SharedVar Q → ℂ) (j : Option P) (p : P) :
    sharedRel (w ∘ sharedRename e) j p = sharedRel w (e.optionCongr j) (e p) := by
  cases j with
  | some j => rfl
  | none =>
    change -(∑ k, sharedY w (e k) (e p)) = -(∑ k, sharedY w k (e p))
    exact congrArg Neg.neg (e.sum_comp (fun k => sharedY w k (e p)))

private theorem dot_eq (e : P ≃ Q) (w : SharedVar Q → ℂ) (j : Option P) (f : P → ℂ) :
    sharedDot (sharedRel (w ∘ sharedRename e) j) f =
      sharedDot (sharedRel w (e.optionCongr j)) (f ∘ e.symm) := by
  unfold sharedDot
  simp_rw [rel_eq]
  refine Eq.trans ?_ (e.sum_comp (fun p => sharedRel w (e.optionCongr j) p * (f ∘ e.symm) p))
  simp

theorem h_witness_reindex (e : P ≃ Q) (color : Q → Fin 2) (s : Option P → ℂ)
    (w : SharedVar Q → ℂ) (hw : HKills color (s ∘ e.symm.optionCongr) w) :
    HKills (color ∘ e) s (w ∘ sharedRename e) := by
  intro f hd hr
  let g : HCols Q → ℂ := fun (u,p,d) => f (u,e.symm p,d)
  have hg : g=0 := by
    apply hw g
    · intro p u
      simpa [g] using hd (e.symm p) u
    · intro j d
      have h := hr (e.symm.optionCongr j) d
      simp_rw [dot_eq] at h
      simpa [g,Equiv.optionCongr_symm,Function.comp_def] using h
  funext ⟨u,p,d⟩
  simpa [g] using congrFun hg (u,e p,d)

#print axioms h_witness_reindex
end
end RectangularH3.OneSided
