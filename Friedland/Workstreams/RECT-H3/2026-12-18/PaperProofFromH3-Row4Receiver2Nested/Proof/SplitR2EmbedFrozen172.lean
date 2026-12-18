import SplitR2EmbedData172
import SplitFrozenNestedPolynomial172

namespace RectangularH3.SmallWide.Split169

private def offset593 {n : ℕ} (a : ℕ) (h : a+n≤593) : Fin n ↪ Fin 593 where
  toFun j := ⟨a+j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (by have e' := congrArg Fin.val e; change a+i.val=a+j.val at e'; omega)

private theorem offset593_val {n : ℕ} (a : ℕ) (h : a+n≤593) (j : Fin n) :
    (offset593 a h j).val=a+j.val := rfl

theorem r2OutsideMembership (X : R2EmbeddingData) (h : R2EmbeddingOK X) (j : Fin X.outside.length) :
    (r2OutsideEmb X h j).val∈X.outside := List.getElem_mem j.isLt

def r2FrozenLabels (X : R2EmbeddingData) (h : R2EmbeddingOK X) :
    RectangularH3.SmallWide.Split172.Labels 593 X.m X.s 39 X.outside.length X.reserved.length where
  donor := offset593 X.base h.phys_bounds.1
  successor := offset593 X.succBase h.phys_bounds.2
  receiver := offset593 79 (by decide)
  ordinary := r2OutsideEmb X h
  reserved := r2ReservedEmb X h
  distinct := by
    rintro (i|(i|(i|i))) (j|(j|(j|j))) e
    all_goals simp only [Sum.elim_inl,Sum.elim_inr] at e
    all_goals have z := congrArg Fin.val e
    all_goals try simp only [offset593_val] at z
    all_goals have hi := i.isLt; have hj := j.isLt
    all_goals obtain ⟨a,b,c⟩ := h.intervals
    all_goals try have oi := get_outside_bounds X h _ (r2OutsideMembership X h i)
    all_goals try have oj := get_outside_bounds X h _ (r2OutsideMembership X h j)
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq]
    all_goals
      first
      | exact Fin.ext (by omega)
      | exact (r2OutsideEmb X h).injective e
      | exfalso; omega

#print axioms r2FrozenLabels
end RectangularH3.SmallWide.Split169
