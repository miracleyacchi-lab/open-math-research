import EarlyPureReceivingFilled98

namespace RectangularH3.EarlyTransport46
open Matrix
open scoped BigOperators

variable {r k e : ℕ}

/-- With the middle labels already chosen on one full-spark open, add
the actual ordinary exterior labels and obtain onto middle rows at each
third slot without changing any raw middle coordinates. -/
theorem fixed_middle_physical_slots103
    (load : Fin e → ℕ) (cap : ∀ z, load z ≤ k)
    (outside reserved : Finset (Fin r)) (hsub : reserved ⊆ outside)
    (D : ℕ) (account : (∑ z, load z) = reserved.card + D) (demand : e*k ≤ outside.card + D)
    (part : ∀ z, Fin (load z) ↪ Fin r)
    (hpart : ∀ z j, part z j ∈ reserved)
    (Y : Matrix (Fin r) (Fin k) ℂ)
    (hY : ∀ l : Fin k ↪ Fin r, (∀ j, l j ∈ outside) → IsUnit (Y.submatrix l id)) :
    ∃ (fill : (Σ z : Fin e, Fin (k-load z)) ↪ Fin r)
      (list : Fin e → Fin k ↪ Fin r),
      (∀ j, fill j ∈ outside ∧ fill j ∉ reserved) ∧
      (∀ z j, list z ((finCongr (Nat.add_sub_of_le (cap z))) (Fin.castAdd (k-load z) j)) = part z j) ∧
      (∀ z j, list z ((finCongr (Nat.add_sub_of_le (cap z))) (Fin.natAdd (load z) j)) = fill ⟨z,j⟩) ∧
      ∀ z, Function.Surjective (fun u => vecMul u (Y.submatrix (list z) id)) := by
  obtain ⟨fill,hout,hnew⟩ := Centered.fill_unreserved_demand111 load cap outside reserved
    hsub D account demand
  let merge (z : Fin e) : (Fin (load z) ⊕ Fin (k-load z)) ↪ Fin r :=
    ⟨Sum.elim (part z) (fun j => fill ⟨z,j⟩),by
      intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl ((part z).injective h)
        | inr j =>
          change part z i = fill ⟨z,j⟩ at h
          exact (hnew ⟨z,j⟩ (h ▸ hpart z i)).elim
      | inr i =>
        cases y with
        | inl j =>
          change fill ⟨z,i⟩ = part z j at h
          exact (hnew ⟨z,i⟩ (h.symm ▸ hpart z j)).elim
        | inr j =>
          have he : (⟨z,i⟩ : Σ z : Fin e, Fin (k-load z)) = ⟨z,j⟩ := fill.injective h
          exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩
  let reindex (z : Fin e) : Fin (load z) ⊕ Fin (k-load z) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (cap z)))
  let list (z : Fin e) := (reindex z).symm.toEmbedding.trans (merge z)
  refine ⟨fill,list,fun j => ⟨hout j,hnew j⟩,?_,?_,fun z => ?_⟩
  · intro z j
    change merge z ((reindex z).symm ((reindex z) (.inl j))) = part z j
    rw [Equiv.symm_apply_apply]
    rfl
  · intro z j
    change merge z ((reindex z).symm ((reindex z) (.inr j))) = fill ⟨z,j⟩
    rw [Equiv.symm_apply_apply]
    rfl
  · apply Matrix.vecMul_surjective_iff_isUnit.mpr
    apply hY (list z)
    intro j
    change merge z ((reindex z).symm j) ∈ outside
    generalize (reindex z).symm j = p
    cases p with
    | inl i => exact hsub (hpart z i)
    | inr i => exact hout ⟨z,i⟩

#print axioms fixed_middle_physical_slots103
end RectangularH3.EarlyTransport46
