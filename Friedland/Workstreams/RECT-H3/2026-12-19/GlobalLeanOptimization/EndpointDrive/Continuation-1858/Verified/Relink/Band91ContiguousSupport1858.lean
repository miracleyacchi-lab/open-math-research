import Band91BlockSystemR41858

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def band91FreshLabel1858 (lo p : ℕ) (h : lo+p ≤ 91) (j : Fin p) : Fin 91 :=
  ⟨lo+j.val,by have := j.isLt; omega⟩

theorem band91_contiguous_support_sum1858 {p lo : ℕ} (h : lo+p ≤ 91)
    (t : Fin 134) (old : Fin 91) (hold : old.val < lo)
    (z : Band91Coeff1858)
    (hOff : ∀ k : Fin 91, k ≠ old → (k.val < lo ∨ lo+p ≤ k.val) →
      raw91seed1.coordZ t k = 0)
    (i : Fin 35) :
    (∑ k : Fin 91, raw91seed1.coordZ t k * z k i) =
      raw91seed1.coordZ t old * z old i +
        ∑ j : Fin p, raw91seed1.coordZ t (band91FreshLabel1858 lo p h j) *
          z (band91FreshLabel1858 lo p h j) i := by
  let e : Fin p ↪ Fin 91 :=
    ⟨band91FreshLabel1858 lo p h,by
      intro a b he
      have hv : lo+a.val = lo+b.val := congrArg Fin.val he
      exact Fin.ext (by omega)⟩
  let w (k : Fin 91) := raw91seed1.coordZ t k * z k i
  let f : Finset (Fin 91) := Finset.univ.map e
  have hmem (k : Fin 91) (hk : lo ≤ k.val ∧ k.val < lo+p) : k ∈ f := by
    let j : Fin p := ⟨k.val-lo,by omega⟩
    have hj : e j = k := by
      apply Fin.ext
      change lo+(k.val-lo)=k.val
      omega
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩
  have ho : old ∉ f := by
    intro he
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp he
    have hv : lo+j.val = old.val := congrArg Fin.val hj
    omega
  have hs : (∑ k ∈ insert old f, w k) = ∑ k : Fin 91, w k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hk1 : k ≠ old := fun hk1 => hk (Finset.mem_insert.mpr (Or.inl hk1))
    have hk2 : k.val < lo ∨ lo+p ≤ k.val := by
      by_contra! hh
      exact hk (Finset.mem_insert.mpr (Or.inr (hmem k hh)))
    exact (congrArg (fun q => q*z k i) (hOff k hk1 hk2)).trans (zero_mul _)
  change (∑ k : Fin 91, w k) = w old + _
  rw [←hs, Finset.sum_insert ho]
  exact congrArg (w old + ·) (Finset.sum_map _ _ _)

#print axioms band91_contiguous_support_sum1858
end RectangularH3.LowDeficit.BAND
