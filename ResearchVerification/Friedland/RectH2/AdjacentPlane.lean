import ResearchVerification.Friedland.RectH2.NarrowStrip

/-! Faithful port of c8501590fc9141b0284fc1a4922fe5e88107041e,
Friedland/Research/2026-12-09/common-column-amplification/PROOF.md §2.
The diagonal plane D2 uses x_t=z_t=e_t, y_t=(1,t), with the same
factor tuple for every tensor. The shared-column cross and odd
triple certificates are separate remaining obligations. -/
namespace ResearchVerification.Friedland.RectH2.AdjacentPlane

open scoped BigOperators Nat

/-- The adjacent-width expectation is exactly ceil(3b/2). -/
theorem adjacent_rank (b : ℕ) :
    expected b (b+1) = (3*b+1)/2 := by
  apply le_antisymm (NarrowStrip.adjacent_rank_upper b)
  have hr := NarrowStrip.rank_budget b (b+1)
  have hr' : (3*b)*(b+1) ≤ (2*expected b (b+1))*(b+1) := by
    calc
      _ ≤ (b+(b+1)+1)*expected b (b+1) := hr
      _ = _ := by ring
  have h : 3*b ≤ 2*expected b (b+1) := by
    by_contra! hbad
    have hs := mul_lt_mul_of_pos_right hbad (by omega : 0 < b+1)
    exact (not_le_of_gt hs) hr'
  omega

/-- Original D2: the full tangent in a × 2 × a at exactly a
actual triples. This is the two-slope interpolation argument
from the paper, not a generic rank or independent-entry premise. -/
theorem plane_diagonal (a : ℕ) :
    ActualSpan (Fin a) (Fin 2) (Fin a) (Fin a) := by
  classical
  let X : Fin a → Fin a → ℂ := fun t i => if t=i then 1 else 0
  let Y : Fin a → Fin 2 → ℂ := fun t j =>
    if j=0 then 1 else (t.val:ℂ)
  refine ⟨X,Y,X,?_⟩
  intro T
  let u : Fin a → Fin a → ℂ := fun t i =>
    if t=i then 0 else
      (T i 1 t-(i.val:ℂ)*T i 0 t)/((t.val:ℂ)-(i.val:ℂ))
  let v : Fin a → Fin 2 → ℂ := fun t j => T t j t
  let w : Fin a → Fin a → ℂ := fun t k =>
    if t=k then 0 else T t 0 k-u k t
  refine ⟨u,v,w,?_⟩
  intro i j k
  have hfirst : (∑ t : Fin a,u t i*(Y t j*X t k)) =
      u k i*Y k j := by
    rw [Finset.sum_eq_single k]
    · simp [X]
    · intro t _ ht
      simp [X,ht]
    · simp
  have hsecond : (∑ t : Fin a,X t i*(v t j*X t k)) =
      v i j*X i k := by
    rw [Finset.sum_eq_single i]
    · simp [X]
    · intro t _ ht
      simp [X,ht]
    · simp
  have hthird : (∑ t : Fin a,X t i*(Y t j*w t k)) =
      Y i j*w i k := by
    rw [Finset.sum_eq_single i]
    · simp [X]
    · intro t _ ht
      simp [X,ht]
    · simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hfirst,hsecond,hthird]
  by_cases hik : i=k
  · subst k
    simp [u,v,w,X]
  · have hki : k≠i := Ne.symm hik
    have hst : (k.val:ℂ)≠(i.val:ℂ) := by
      intro he
      have hn : k.val=i.val := by exact_mod_cast he
      exact hki (Fin.ext hn)
    have hc : ((k.val:ℂ)-(i.val:ℂ))*u k i =
        T i 1 k-(i.val:ℂ)*T i 0 k := by
      dsimp only [u]
      rw [if_neg hki]
      field_simp [sub_ne_zero.mpr hst] <;> ring
    have hX : X i k=0 := if_neg hik
    have hw : w i k=T i 0 k-u k i := if_neg hik
    rw [hX,mul_zero,add_zero,hw]
    fin_cases j
    · change T i 0 k=u k i*1+1*(T i 0 k-u k i)
      ring
    · change T i 1 k=u k i*(k.val:ℂ)+(i.val:ℂ)*(T i 0 k-u k i)
      calc
        T i 1 k=(T i 1 k-(i.val:ℂ)*T i 0 k)+(i.val:ℂ)*T i 0 k := by ring
        _ = _ := by
          rw [← hc]
          ring

#print axioms adjacent_rank
#print axioms plane_diagonal
end ResearchVerification.Friedland.RectH2.AdjacentPlane
