import A4ManyH
import A4ManyFrame
import Mathlib.Logic.Equiv.Set

namespace RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P T : Type*} [Fintype P] [Fintype T] [DecidableEq T]

abbrev ThirdSpace (m : ℕ) (T : Type*) := (Fin 2 × Bucket m) ⊕ T
abbrev dropHead {A B : Type*} (e : A → B) := {b // b ∉ Set.range e}

def splitHead {A B : Type*} (e : A → B) (h : Function.Injective e) :
    B ≃ A ⊕ dropHead e := by
  classical
  exact ((Equiv.sumCongr (Equiv.ofInjective e h) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))).symm

theorem split_head {A B : Type*} (e : A → B) (h : Function.Injective e) (a : A) :
    (splitHead e h).symm (.inl a)=e a := by
  classical
  simp [splitHead]

def slot (u : Fin 2) (k : Bucket m) : ThirdSpace m T → ℂ := pAxis (.inl (u,k))

variable (E : Labels P m ≃ Bucket m ⊕ T) (tag : Labels P m → Bucket m)
    (h : ∀ k, tag (E.symm (.inl k))=k)

def frame (u : Fin 2) (j : Labels P m) : ThirdSpace m T → ℂ :=
  slot u (tag j)+(E j).elim (fun _ => 0) (fun t => pAxis (.inr t))

include h in
theorem member (u : Fin 2) (k : Bucket m) :
    slot (T:=T) u k ∈ Submodule.span ℂ (Set.range (frame E tag u)) := by
  exact Submodule.subset_span ⟨E.symm (.inl k),by simp [frame,h]⟩

include h in
theorem common (u : Fin 2) (t : T) :
    pAxis (.inr t : ThirdSpace m T) ∈ Submodule.span ℂ (Set.range (frame E tag u)) := by
  let L := Submodule.span ℂ (Set.range (frame E tag u))
  have hz : frame E tag u (E.symm (.inr t)) ∈ L := Submodule.subset_span ⟨_,rfl⟩
  simpa only [frame,Equiv.apply_symm_apply,Sum.elim_inr,add_sub_cancel_left] using
    L.sub_mem hz (member E tag h u (tag (E.symm (.inr t))))

include h in
theorem frame_mark (u v : Fin 2) (j : Labels P m) :
    frame E tag u j - slot u (tag j) ∈ Submodule.span ℂ (Set.range (frame E tag v)) := by
  unfold frame
  rw [add_sub_cancel_left]
  cases E j with
  | inl _ => exact Submodule.zero_mem _
  | inr t => exact common E tag h v t

include h in
theorem frame_top (u v : Fin 2) (hu : u≠v) :
    Submodule.span ℂ (Set.range (frame E tag v) ∪ Set.range (slot (m:=m) (T:=T) u))=⊤ := by
  let W := frame E tag v
  let X := slot (m:=m) (T:=T) u
  have incl : Submodule.span ℂ (Set.range W) ≤ Submodule.span ℂ (Set.range W ∪ Set.range X) :=
    Submodule.span_mono Set.subset_union_left
  apply top_unique
  rw [← p_axis_span (P:=ThirdSpace m T)]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨d,k⟩|t,rfl⟩
  · by_cases hdu : d=u
    · subst d; exact Submodule.subset_span (Or.inr ⟨k,rfl⟩)
    · have hdv : d=v := by omega
      subst d; exact incl (member E tag h v k)
  · exact incl (common E tag h v t)

#print axioms frame_mark
#print axioms frame_top
end
end RectangularH3.OneSided.Many.Symmetric
