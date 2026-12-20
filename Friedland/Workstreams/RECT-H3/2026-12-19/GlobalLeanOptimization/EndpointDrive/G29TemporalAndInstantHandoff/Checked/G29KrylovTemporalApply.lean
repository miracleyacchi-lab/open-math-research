import G29KrylovTemporal

namespace RectangularH3.Krylov
noncomputable section
open Polynomial Matrix
open scoped BigOperators Matrix

def tracePoly (x : ℕ → ℕ) (ell : ℕ) : ℕ[X] :=
  ∑ j ∈ Finset.range ell, monomial j (x j)

theorem coeff_tracePoly (x : ℕ → ℕ) {ell i : ℕ} (hi : i<ell) :
    (tracePoly x ell).coeff i = x i := by
  classical
  simp [tracePoly, coeff_monomial, eq_comm, hi]

theorem temporal_steps_of_sparse_exact
    {n m : ℕ} (hn : n≤2208)
    (A : Matrix (Fin n) (Fin n) ℕ) (support : Fin n → Finset (Fin n))
    (ha : ∀ i j, A i j≤1008) (hzero : ∀ i j, j∉support i → A i j=0)
    (state : ℕ → Fin n → ℕ) (carry : ℕ → Fin n → ℕ)
    (hs : ∀ k≤m, ∀ j, state k j≤1023)
    (hu : ∀ k<m, ∀ i, carry k i≤2^22-1)
    (he : ∀ i, (∑ j ∈ support i, A i j * (tracePoly (fun k => state k j) m).eval (2^32)) %
      (2^32)^m = ((tracePoly (fun k => state (k+1) i) m).eval (2^32) +
        1009*(tracePoly (fun k => carry k i) m).eval (2^32)) % (2^32)^m) :
    ∀ k<m, (fun i => (state (k+1) i : ZMod 1009)) =
      (A.map (Nat.castRingHom (ZMod 1009))).mulVec (fun i => (state k i : ZMod 1009)) := by
  let S j := tracePoly (fun k => state k j) m
  let T j := tracePoly (fun k => state (k+1) j) m
  let U j := tracePoly (fun k => carry k j) m
  have h (i : Fin n) (k : ℕ) (hk : k<m) :
      (∑ j, (A i j : ZMod 1009) * ((S j).coeff k : ZMod 1009)) =
        ((T i).coeff k : ZMod 1009) := by
    apply temporal_step_of_exact_pack hn A S T U ha
    · intro j t ht
      exact (coeff_tracePoly _ ht).symm ▸ hs t ht.le j
    · intro j t ht
      exact (coeff_tracePoly _ ht).symm ▸ hs (t+1) ht j
    · intro j t ht
      exact (coeff_tracePoly _ ht).symm ▸ hu t ht j
    · intro i
      have hx : (∑ j ∈ support i, A i j * (S j).eval (2^32)) =
        ∑ j, A i j * (S j).eval (2^32) :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by rw [hzero i j hj, zero_mul])
      rw [← hx]
      exact he i
    · exact hk
  intro k hk
  funext i
  have H := h i k hk
  simp only [S,T,coeff_tracePoly _ hk] at H
  exact H.symm

theorem observer_of_exact_pack {n m : ℕ} (hn : n≤2208)
    (u : Fin n → ℕ) (state : ℕ → Fin n → ℕ) (s c : ℕ → ℕ)
    (hu : ∀ i, u i≤1008)
    (hx : ∀ t<m, ∀ i, state t i≤1023)
    (hs : ∀ t<m, s t≤1023) (hc : ∀ t<m, c t≤2^22-1)
    (he : (∑ j, u j * (tracePoly (fun t => state t j) m).eval (2^32)) % (2^32)^m =
      ((tracePoly s m).eval (2^32) + 1009*(tracePoly c m).eval (2^32)) % (2^32)^m) :
    ∀ t<m, (s t : ZMod 1009) = (fun j => (u j : ZMod 1009)) ⬝ᵥ (fun j => (state t j : ZMod 1009)) := by
  intro t ht
  by_cases hn0 : n=0
  · cases hn0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_mod] at he
    simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
    have H := prefix_coeff_mod_of_packed_eval (p:=1009) (m:=m)
      (by decide : 0<(2:ℕ)^32) 0 (tracePoly s m) (tracePoly c m)
    have hT (k : ℕ) (hk : k<m) : (tracePoly s m).coeff k + 1009*(tracePoly c m).coeff k < 2^32 := by
      rw [coeff_tracePoly _ hk, coeff_tracePoly _ hk]
      calc
        _ ≤ 1023+1009*(2^22-1) := Nat.add_le_add (hs k hk) (Nat.mul_le_mul_left _ (hc k hk))
        _ < 2^32 := by decide
    have hr := H (by simp) hT (by simpa using he) t ht
    simpa [coeff_tracePoly _ ht, eq_comm] using hr
  · let iz : Fin n := ⟨0,Nat.pos_of_ne_zero hn0⟩
    let A : Matrix (Fin n) (Fin n) ℕ := fun _ j => u j
    let S j := tracePoly (fun t => state t j) m
    let T : Fin n → ℕ[X] := fun _ => tracePoly s m
    let U : Fin n → ℕ[X] := fun _ => tracePoly c m
    have H := temporal_step_of_exact_pack hn A S T U
      (fun _ j => hu j)
      (fun j t ht => (coeff_tracePoly _ ht).symm ▸ hx t ht j)
      (fun _ t ht => (coeff_tracePoly _ ht).symm ▸ hs t ht)
      (fun _ t ht => (coeff_tracePoly _ ht).symm ▸ hc t ht)
      (fun _ => he) iz t ht
    simpa only [A, S, T, coeff_tracePoly _ ht, dotProduct] using H.symm

#print axioms temporal_steps_of_sparse_exact
#print axioms observer_of_exact_pack
end
end RectangularH3.Krylov
