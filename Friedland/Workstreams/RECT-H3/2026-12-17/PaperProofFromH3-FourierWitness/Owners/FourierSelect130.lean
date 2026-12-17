import FourierColumnLifting129
import FourierOwnership130
import FourierRadialCount130
import Mathlib.Logic.Equiv.Set

/-! Select true radial labels, keeping all original owners, and delete
the virtual own-column entries by an explicit embedding on the arms. -/
namespace RectangularH3.Fourier130
open RectangularH3.Fourier129
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Extend an existing embedding across an arbitrary prescribed placement
of its owners in the final label space, preserving the pointwise marks. -/
theorem retain_embedding_of_owner {F : Type*} [Fintype F]
    (pre : I ↪ J) (loc : I ↪ F) (hhi : Fintype.card F ≤ Fintype.card J) :
    ∃ retain : F ↪ J, ∀ i, retain (loc i) = pre i := by
  classical
  let S := Set.range pre
  let T := Set.range loc
  let eS : I ≃ S := Equiv.ofInjective pre pre.injective
  let eT : I ≃ T := Equiv.ofInjective loc loc.injective
  let CS := ↥(Sᶜ : Set J)
  let CT := ↥(Tᶜ : Set F)
  let _ : Fintype S := Fintype.ofFinite _
  let _ : Fintype T := Fintype.ofFinite _
  let _ : Fintype CS := Fintype.ofFinite _
  let _ : Fintype CT := Fintype.ofFinite _
  let s : I ⊕ CS ≃ J :=
    (Equiv.sumCongr eS (Equiv.refl CS)).trans (Equiv.Set.sumCompl S)
  let t : I ⊕ CT ≃ F :=
    (Equiv.sumCongr eT (Equiv.refl CT)).trans (Equiv.Set.sumCompl T)
  have hs := Fintype.card_congr s
  have ht := Fintype.card_congr t
  rw [Fintype.card_sum] at hs ht
  have hfit : Fintype.card CT ≤ Fintype.card CS := by omega
  obtain ⟨take⟩ := Function.Embedding.nonempty_of_card_le hfit
  refine ⟨t.symm.toEmbedding.trans
      (((Function.Embedding.refl I).sumMap take).trans s.toEmbedding), ?_⟩
  intro i
  have he : t (.inl i) = loc i := by
    change (Equiv.Set.sumCompl T) (.inl (eT i)) = loc i
    rfl
  rw [← he]
  change s (((Function.Embedding.refl I).sumMap take) (t.symm (t (.inl i)))) = pre i
  rw [t.symm_apply_apply]
  change (Equiv.Set.sumCompl S) (.inl (eS i)) = pre i
  rfl

theorem retain_embedding (pre : I ↪ J) (r : ℕ)
    (hlo : Fintype.card I ≤ r) (hhi : r ≤ Fintype.card J) :
    ∃ (whereOwner : I ↪ Fin r) (retain : Fin r ↪ J),
      ∀ i, retain (whereOwner i) = pre i := by
  have hfit : Fintype.card I ≤ Fintype.card (Fin r) := by simpa using hlo
  obtain ⟨loc⟩ := Function.Embedding.nonempty_of_card_le hfit
  obtain ⟨keep,hkeep⟩ := retain_embedding_of_owner pre loc (by simpa using hhi)
  exact ⟨loc,keep,hkeep⟩

variable {B D K C : Type*}
variable [Fintype B] [Fintype D]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The first pair in a radial label remains the owner's original
marked pair, and every third-coordinate copy of that radial is kept.
The arm of each owner in its own second column is *not* retained. -/
theorem genuine_lists_exact
    (pre : I ↪ B) (col : I → C) [DecidableEq C]
    (r : ℕ) (hlo : Fintype.card I ≤ r) (hhi : r ≤ Fintype.card B + Fintype.card D)
    (radialCopy : K × (B ⊕ D) → V) (virtualArm : I × C → V)
    (hall : LinearIndependent ℂ (Sum.elim radialCopy virtualArm)) :
    ∃ (whereOwner : I ↪ Fin r) (retain : Fin r ↪ B ⊕ D),
      (∀ i, retain (whereOwner i) = .inl (pre i)) ∧
      LinearIndependent ℂ (Sum.elim
        (fun p : K × Fin r => radialCopy (p.1,retain p.2))
        (fun p : {p : I × C // p.2 ≠ col p.1} => virtualArm p.val)) := by
  obtain ⟨loc, keep, hk⟩ := retain_embedding
    (pre.trans Function.Embedding.inl : I ↪ B ⊕ D) r hlo (by simpa using hhi)
  refine ⟨loc, keep, hk, ?_⟩
  exact retain_two_lists ((Function.Embedding.refl K).prodMap keep)
    (Function.Embedding.subtype (fun p : I × C => p.2 ≠ col p.1))
    radialCopy virtualArm hall

/-- A capacity witness can be used at a smaller load. Retain every
capacity owner as a true radial, even though only a prescribed sublist
of its off-owner-column arms is needed. The active labels have the
specified original final indices. -/
theorem genuine_lists_prescribed
    {A : Type*} [Fintype A]
    (pre : I ↪ B) (use : A ↪ I) (active : A ↪ Fin r)
    (col : I → C) [DecidableEq C]
    (hlo : Fintype.card I ≤ r) (hhi : r ≤ Fintype.card B + Fintype.card D)
    (radialCopy : K × (B ⊕ D) → V) (virtualArm : I × C → V)
    (hall : LinearIndependent ℂ (Sum.elim radialCopy virtualArm)) :
    ∃ (whereOwner : I ↪ Fin r) (retain : Fin r ↪ B ⊕ D),
      (∀ j, whereOwner (use j) = active j) ∧
      (∀ i, retain (whereOwner i) = .inl (pre i)) ∧
      LinearIndependent ℂ (Sum.elim
        (fun p : K × Fin r => radialCopy (p.1,retain p.2))
        (fun p : {p : A × C // p.2 ≠ col (use p.1)} => virtualArm (use p.val.1,p.val.2))) := by
  obtain ⟨whereOwner,hactive⟩ := retain_embedding_of_owner active use (by simpa using hlo)
  obtain ⟨keep,hkeep⟩ := retain_embedding_of_owner
    (pre.trans Function.Embedding.inl : I ↪ B ⊕ D) whereOwner (by simpa using hhi)
  refine ⟨whereOwner,keep,hactive,hkeep,?_⟩
  let arm := (Function.Embedding.subtype (fun p : A × C => p.2 ≠ col (use p.1))).trans
    (use.prodMap (Function.Embedding.refl C))
  exact retain_two_lists ((Function.Embedding.refl K).prodMap keep)
    arm radialCopy virtualArm hall

#print axioms retain_embedding_of_owner
#print axioms genuine_lists_prescribed
#print axioms retain_embedding
#print axioms genuine_lists_exact
end
end RectangularH3.Fourier130
