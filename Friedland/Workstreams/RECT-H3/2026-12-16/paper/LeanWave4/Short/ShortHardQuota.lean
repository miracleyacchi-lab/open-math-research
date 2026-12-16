import BalancedParts
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Reserved-edge quotas for the hard short-axis repair

Remove the reserved edges. Using exact part sums, pair all remaining
occurrences without any edge between a matched high and low vertex.
This is combinatorial input for G59 §3, not the geometric repair itself.
-/
namespace RectangularH3.ShortEdges
open scoped BigOperators

theorem pair_parts {V : Type*} [Fintype V] {r : ℕ} (q : V → ℕ)
    (hs : (∑ i,q i)=r+r) (hq : ∀ i, q i ≤ r) :
    ∃ f : Fin r ⊕ Fin r ≃ (Σ i, Fin (q i)),
      ∀ k : Fin r, (f (.inl k)).1 ≠ (f (.inr k)).1 := by
  classical
  let e := Fintype.equivFin V
  let q' := fun i => q (e.symm i)
  have hs' : (∑ i,q' i)=r+r := by
    rw [show (∑ i,q' i) = ∑ i,q i from e.symm.sum_comp q]
    exact hs
  obtain ⟨f,hf⟩ := pairing q' hs' (fun i=> hq (e.symm i))
  refine ⟨f.trans (Equiv.sigmaCongrLeft (β := fun i : V => Fin (q i)) e.symm),?_⟩
  intro k he
  exact hf k (e.symm.injective he)

theorem reserve_many_bound {a k r ell : ℕ} (ha : 4≤a) (hk : 4≤k)
    (hw : 2*ell≤a) (hd : 2*r=a*k+(a-ell)) :
    2*k-1 ≤ r-ell ∧ k+1 ≤ r-ell := by
  have hmul1 : a*k = 4*k+(a-4)*k := by
    rw [← Nat.add_mul,show 4+(a-4)=a by omega]
  have hmul2 : (a-4)*4 ≤ (a-4)*k := Nat.mul_le_mul_left _ hk
  omega

theorem reserve_one_bound {a k r : ℕ} (ha : 4≤a) (hk : 1≤k)
    (hd : 2*r=a*k+(a-1)) : 2*k ≤ r-1 ∧ k+1 ≤ r-1 := by
  have ha' : 5≤a := by
    by_contra! hn
    have he : a=4 := by omega
    subst a
    omega
  have hm : 5*k≤a*k := Nat.mul_le_mul_right _ ha'
  omega

def multipleQuota (a k ell : ℕ) : Fin ell ⊕ Fin (a-2*ell) → ℕ :=
  Sum.elim (fun _=>2*k-1) (fun _=>k+1)

theorem multiple_total {a k ell : ℕ} (hk : 1≤k) (hℓ : 2*ell≤a) :
    (∑ i,multipleQuota a k ell i) + 2*ell = a*k+(a-ell) := by
  rw [Fintype.sum_sum_type]
  simp [multipleQuota]
  have h : a = 2*ell+(a-2*ell) := by omega
  have h₁ : ell*(2*k-1)+ell = 2*ell*k := by
    calc
      ell*(2*k-1)+ell = ell*((2*k-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := by rw [show 2*k-1+1=2*k by omega]; ring
  have h₂ : a*k=2*ell*k+(a-2*ell)*k := by
    calc
      a*k = (2*ell+(a-2*ell))*k := congrArg (·*k) h
      _ = _ := Nat.add_mul _ _ _
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Every residual occurrence is matched across parts. For ell≥2 each
paired part has already lost two occurrences to the reserved cycle. -/
theorem reserve_many_pairing {a k r ell : ℕ} (ha : 4≤a) (hk : 4≤k)
    (hℓ : 2*ell≤a) (hd : 2*r=a*k+(a-ell)) :
    ∃ f : Fin (r-ell) ⊕ Fin (r-ell) ≃
      (Σ i, Fin (multipleQuota a k ell i)),
      ∀ j : Fin (r-ell), (f (.inl j)).1 ≠ (f (.inr j)).1 := by
  have h := reserve_many_bound ha hk hℓ hd
  have hs := multiple_total (a:=a) (k:=k) (ell:=ell) (by omega) hℓ
  apply pair_parts (multipleQuota a k ell)
  · omega
  · rintro (i|i)
    · exact h.1
    · exact h.2

def singleQuota (a k : ℕ) : Unit ⊕ (Unit ⊕ Fin (a-3)) → ℕ :=
  Sum.elim (fun _=>2*k) (Sum.elim (fun _=>k) (fun _=>k+1))

/-- One reserved edge uses an unmatched high as its second endpoint;
the three residual quota types use every remaining occurrence. -/
theorem reserve_one_pairing {a k r : ℕ} (ha : 4≤a) (hk : 1≤k)
    (hd : 2*r=a*k+(a-1)) :
    ∃ f : Fin (r-1) ⊕ Fin (r-1) ≃
      (Σ i, Fin (singleQuota a k i)),
      ∀ j : Fin (r-1), (f (.inl j)).1 ≠ (f (.inr j)).1 := by
  have h := reserve_one_bound ha hk hd
  apply pair_parts (singleQuota a k)
  · rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [singleQuota]
    have hsplit : a*k=3*k+(a-3)*k := by
      rw [← Nat.add_mul,show 3+(a-3)=a by omega]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · rintro (i|j)
    · exact h.1
    · rcases j with i|i
      · exact (show k≤2*k by omega).trans h.1
      · exact h.2

#print axioms reserve_one_pairing
#print axioms reserve_one_bound
#print axioms reserve_many_pairing

end RectangularH3.ShortEdges
