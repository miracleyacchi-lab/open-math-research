import CyclicRawVandermonde2320
import G29OneTargetNativeLabels
import G29OneTargetAllocationFacts

namespace RectangularH3.G29OneTarget
open Matrix

def ownerNext2320 (i : Fin 25) : Fin 25 := ⟨next i.val, Nat.mod_lt _ (by decide)⟩
def ownerPrev2320 (i : Fin 25) : Fin 25 := ⟨prev i.val, Nat.mod_lt _ (by decide)⟩

theorem next_ne2320 (i : Fin 25) : ownerNext2320 i ≠ i := by
  have h : ∀ t : Fin 25, ownerNext2320 t ≠ t := by decide +kernel
  exact h i

theorem prev_ne2320 (i : Fin 25) : i ≠ ownerPrev2320 i := by
  have h : ∀ t : Fin 25, t ≠ ownerPrev2320 t := by decide +kernel
  exact h i

private theorem label_ne2320 {i j : Fin 25} (h : i≠j)
    (u : Fin (M i.val)) (v : Fin (M j.val)) :
    nativeLabel i u ≠ nativeLabel j v := by
  have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne hne with hj|hj
  · intro e
    exact (ne_of_lt (native_labels_disjoint i j hj u v)) (congrArg Fin.val e)
  · intro e
    exact (ne_of_lt (native_labels_disjoint j i hj v u)) (congrArg Fin.val e.symm)

def twoNative2320 {n : ℕ} (i j : Fin 25) (h : i≠j)
    (s : Fin n ↪ Fin (M j.val)) : (Fin (M i.val) ⊕ Fin n) ↪ Fin 608 where
  toFun := Sum.elim (nativeLabel i) (nativeLabel j ∘ s)
  inj' := by
    intro p q e
    rcases p with p|p <;> rcases q with q|q
    · exact congrArg Sum.inl (native_label_injective i e)
    · exact (label_ne2320 h p (s q) e).elim
    · exact (label_ne2320 h q (s p) e.symm).elim
    · exact congrArg Sum.inr (s.injective (native_label_injective j e))

abbrev YChoice2320 (i : Fin 25) := Fin (K (ownerNext2320 i).val) ↪ Fin (M i.val)

def yLabels2320 (i : Fin 25) (s : YChoice2320 i) :=
  twoNative2320 (ownerNext2320 i) i (next_ne2320 i) s

def zLabels2320 (i : Fin 25) :=
  twoNative2320 i (ownerPrev2320 i) (prev_ne2320 i) (Function.Embedding.refl _)

theorem yBankSize2320 (i : Fin 25) : M (ownerNext2320 i).val + K (ownerNext2320 i).val = 47 := by
  have hh := (cyclic_dimensions (ownerNext2320 i)).1
  unfold K
  omega

theorem zBankSize2320 (i : Fin 25) : M i.val + M (ownerPrev2320 i).val ≤ 75 := by
  have h := (cyclic_dimensions i).1
  have hp := (cyclic_dimensions (ownerPrev2320 i)).1
  omega

def G29RawFrame2320 (t : RawYZ2320 → ℂ) : Prop :=
  (∀ i : Fin 25, ∀ s : YChoice2320 i,
    LinearIndependent ℂ (fun j => fun l => t (rawYIndex2320 (yLabels2320 i s j) l))) ∧
  (∀ i : Fin 25,
    LinearIndependent ℂ (fun j => fun l => t (rawZIndex2320 (zLabels2320 i j) l)))

theorem g29_raw_frame_generic2320 :
    Contact.Generic G29RawFrame2320 := by
  classical
  have hY (i : Fin 25) (s : YChoice2320 i) :
      Contact.Generic (fun t : RawYZ2320 → ℂ => LinearIndependent ℂ
        (fun j => fun l => t (rawYIndex2320 (yLabels2320 i s j) l))) := by
    let e := (finSumFinEquiv :
      (Fin (M (ownerNext2320 i).val) ⊕ Fin (K (ownerNext2320 i).val)) ≃
        Fin (M (ownerNext2320 i).val + K (ownerNext2320 i).val))
    have h := vand_raw_minor2320 (e.symm.toEmbedding.trans (yLabels2320 i s))
      (le_of_eq (yBankSize2320 i)) rawYIndex2320 (fun _ _ => rfl)
    apply h.mono
    intro t ht
    simpa only [Function.comp_def, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using ht.comp e e.injective
  have hZ (i : Fin 25) :
      Contact.Generic (fun t : RawYZ2320 → ℂ => LinearIndependent ℂ
        (fun j => fun l => t (rawZIndex2320 (zLabels2320 i j) l))) := by
    let e := (finSumFinEquiv :
      (Fin (M i.val) ⊕ Fin (M (ownerPrev2320 i).val)) ≃ Fin (M i.val + M (ownerPrev2320 i).val))
    have h := vand_raw_minor2320 (e.symm.toEmbedding.trans (zLabels2320 i))
      (zBankSize2320 i) rawZIndex2320 (fun _ _ => rfl)
    apply h.mono
    intro t ht
    simpa only [Function.comp_def, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using ht.comp e e.injective
  have hYall : Contact.Generic (fun t : RawYZ2320 → ℂ => ∀ i : Fin 25, ∀ s : YChoice2320 i,
      LinearIndependent ℂ (fun j => fun l => t (rawYIndex2320 (yLabels2320 i s j) l))) := by
    apply Contact.generic_forall
    intro i
    let inst : Fintype (YChoice2320 i) := Fintype.ofFinite _
    exact Contact.generic_forall (hY i)
  exact hYall.and (Contact.generic_forall hZ)

#print axioms g29_raw_frame_generic2320
end RectangularH3.G29OneTarget
