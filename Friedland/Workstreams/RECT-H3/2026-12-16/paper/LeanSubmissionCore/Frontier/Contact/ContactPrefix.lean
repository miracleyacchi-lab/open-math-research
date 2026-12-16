import ContactRepeated
import ContactRecovery

namespace RectangularH3.Contact
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

def prefixSpan (l : List V) : Submodule K V :=
  Submodule.span K {v | v ∈ l}

omit [FiniteDimensional K V] in
theorem prefixSpan_rank_le (l : List V) : finrank K ↥(prefixSpan (K := K) l) ≤ l.length := by
  classical
  have he : prefixSpan (K := K) l = Submodule.span K (↑l.toFinset : Set V) := by
    unfold prefixSpan
    congr 1
    exact Set.ext (fun _ => List.mem_toFinset.symm)
  rw [he]
  exact (finrank_span_finset_le_card _).trans (List.toFinset_card_le l)

omit [FiniteDimensional K V] in
theorem prefixSpan_append_singleton (l : List V) (v : V) :
    prefixSpan (l ++ [v]) = prefixSpan l ⊔ K ∙ v := by
  unfold prefixSpan
  rw [← Submodule.span_union]
  congr 1
  ext x
  simp [or_comm]

theorem prefix_sum_proper (U : Submodule K V) (l : List V) (n : ℕ)
    (h : finrank K U + n ≤ finrank K V) (hl : l.length < n) :
    U ⊔ prefixSpan l ≠ ⊤ := by
  have hf := Submodule.finrank_sup_add_finrank_inf_eq U (prefixSpan l)
  have hd := prefixSpan_rank_le (K := K) l
  intro he
  rw [he,finrank_top] at hf
  omega

omit [FiniteDimensional K V] in
theorem prefix_disjoint_step (U B : Submodule K V) (v : V)
    (hd : Disjoint U B) (hn : v ∉ U ⊔ B) :
    Disjoint U (B ⊔ K ∙ v) := by
  rw [Submodule.disjoint_def] at hd ⊢
  intro x hx hb
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hb
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hc
  subst c
  have hsum : a • v ∈ U ⊔ B := by
    have hs := (U ⊔ B).sub_mem
      ((show U ≤ U ⊔ B from le_sup_left) hx)
      ((show B ≤ U ⊔ B from le_sup_right) hb)
    convert hs using 1
    rw [← he,add_comm,add_sub_cancel_right]
  have hz : a = 0 := by
    by_contra ha
    exact hn ((Submodule.smul_mem_iff _ ha).mp hsum)
  rw [hz,zero_smul,add_zero] at he
  exact hd x hx (he ▸ hb)

#print axioms prefix_disjoint_step

theorem prefix_tests {I : Type*} (U : I → Submodule K V) (l : List V)
    (h : ∀ j : Fin l.length,
      l[j] ∉ prefixSpan (K := K) (l.take j.val) ∧
        ∀ i, l[j] ∉ U i ⊔ prefixSpan (l.take j.val)) :
    finrank K ↥(prefixSpan (K := K) l) = l.length ∧ ∀ i, Disjoint (U i) (prefixSpan l) := by
  induction l using List.reverseRecOn with
  | nil =>
    have h0 : prefixSpan (K := K) ([] : List V) = ⊥ := by simp [prefixSpan]
    simp [h0]
  | append_singleton l v ih =>
    have hm := ih (fun j => by
      have hh := h ⟨j.val,by simp⟩
      have ht : j.val ≤ l.length := j.isLt.le
      simpa [List.take_append_of_le_length ht,List.getElem_append_left,j.isLt] using hh)
    have hz := h ⟨l.length,by simp⟩
    have hz' : v ∉ prefixSpan (K := K) l ∧ ∀ i, v ∉ U i ⊔ prefixSpan l := by
      simpa [List.take_append_of_le_length (Nat.le_refl _),List.getElem_append_right] using hz
    rw [prefixSpan_append_singleton,Submodule.finrank_sup_span_singleton hz'.1,hm.1]
    refine ⟨by simp,fun i => prefix_disjoint_step _ _ _ (hm.2 i) (hz'.2 i)⟩

#print axioms prefix_tests
end RectangularH3.Contact
