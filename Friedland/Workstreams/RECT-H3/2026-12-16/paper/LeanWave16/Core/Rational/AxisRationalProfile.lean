import AxisFractionProfile

/-! Multicolour periods with arbitrary nonzero fractional numerators.
The last j rows are allowed a different numerator floor(j*u/h).
Unused local slot positions are assigned by capacity, never by
distinguishing more labels than there really are. -/
namespace RectangularH3.AxisGraph
noncomputable section

theorem raise_counts {G : Type} [Fintype G] {n : ℕ}
    (m K : G → ℕ) (hm : ∀ i, m i ≤ K i)
    (h1 : ∑ i, m i ≤ n) (h2 : n ≤ ∑ i, K i) :
    ∃ l : G → ℕ, ∑ i, l i = n ∧ ∀ i, m i ≤ l i ∧ l i ≤ K i := by
  classical
  let A (i : G) := K i - m i
  have h : n - ∑ i, m i ≤ Fintype.card (Σ i, Fin (A i)) := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    have he : (∑ i, A i) + (∑ i, m i) = ∑ i, K i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hm i))
    omega
  let r := n - ∑ i, m i
  obtain ⟨e⟩ : Nonempty (Fin r ↪ Σ i, Fin (A i)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact h)
  let k (i : G) := Fintype.card {t : Fin r // (e t).1 = i}
  have hk : ∑ i, k i = r := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,k] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun t : Fin r => (e t).1))
  refine ⟨fun i => m i + k i, ?_, ?_⟩
  · rw [Finset.sum_add_distrib,hk]
    exact Nat.add_sub_of_le h1
  intro i
  let f : {j : Fin r // (e j).1 = i} ↪ Fin (A i) :=
    ⟨fun j => Fin.cast (congrArg A j.property) (e j.val).2, by
      intro j l hh
      have he (j : {j : Fin r // (e j).1 = i}) :
          e j.val = ⟨i,Fin.cast (congrArg A j.property) (e j.val).2⟩ := by
        have aux {u v : ℕ} (he : u=v) (l : Fin u) : HEq l (Fin.cast he l) := by subst v; rfl
        exact Sigma.ext j.property (aux (congrArg A j.property) (e j.val).2)
      exact Subtype.ext (e.injective ((he j).trans
        ((congrArg (fun y => Sigma.mk i y) hh).trans (he l).symm)))⟩
  have hle : k i ≤ K i - m i := by
    simpa only [k,A,Fintype.card_fin] using Fintype.card_le_of_embedding f
  have := hm i
  change m i ≤ m i+k i ∧ m i+k i ≤ K i
  omega

variable {a b d q h j v z : ℕ}

theorem rational_room (hd : 2*j ≤ d) (hq : j+v+1 ≤ q) (hz : v+1 ≤ z) :
    q+1-z ≤ (d+1)*((q-v)/(j+1)) := by
  let t := (q-v)/(j+1)
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0<j+1)).mpr (by omega)
  have h1 := Nat.mul_le_mul_right t hd
  have h2 := Nat.mul_le_mul_left j ht
  have he : (q-v)%(j+1) + (j+1)*t = q-v := Nat.mod_add_div _ _
  have hr := Nat.mod_lt (q-v) (by omega : 0<j+1)
  change q+1-z ≤ (d+1)*t
  rw [Nat.add_mul,one_mul]
  rw [Nat.add_mul,one_mul] at he
  rw [Nat.mul_assoc] at h1
  rw [mul_one] at h2
  omega

theorem rational_profile (ha : 4 ≤ a) (hj : 1 ≤ j) (hd : 2*j ≤ d)
    (hL : d*q+z ≤ L a b) (hq : j+v+1 ≤ q) (hz : z ≤ q+1) (hv : 1 ≤ v)
    (hcost : d*v ≤ z*j) (hN : (q+1)*j+v ≤ b) :
    Profile a b d ((q+1)*j+v) j := by
  have hzg : v+1 ≤ z := by
    have h0 := Nat.mul_le_mul_right v hd
    have h1 : 2*v*j ≤ z*j := by
      rw [show 2*v*j = 2*j*v by ring]
      exact h0.trans hcost
    have h2 := Nat.le_of_mul_le_mul_right h1 hj
    omega
  obtain ⟨k,hk,hcap⟩ := bounded_counts (rational_room hd hq hzg)
  let m (i : Fin (d+1)) := v + k i*j
  let K (i : Fin (d+1)) := q - k i
  have hloc (i : Fin (d+1)) : k i*(j+1) ≤ q-v :=
    (Nat.le_div_iff_mul_le (by omega : 0<j+1)).mp (hcap i)
  have hslot (i : Fin (d+1)) : m i ≤ K i := by
    have he := hloc i
    rw [Nat.mul_add,mul_one] at he
    dsimp [m,K]
    omega
  have hm : (∑ i, m i) ≤ (q+1)*j+v := by
    simp only [m,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,← Finset.sum_mul,hk]
    have he : (q+1-z)*j + z*j = (q+1)*j := by rw [← Nat.add_mul,Nat.sub_add_cancel hz]
    rw [Nat.add_mul d,one_mul]
    omega
  have hK : (∑ i, K i) + 1 = d*q+z := by
    have he : (∑ i, K i) + (∑ i, k i) = ∑ _ : Fin (d+1), q := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hh := hloc i
      rw [Nat.mul_add,mul_one] at hh
      exact Nat.sub_add_cancel (by omega)
    rw [hk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      Nat.add_mul,one_mul] at he
    omega
  have hn : (q+1)*j+v ≤ ∑ i, K i := by
    have he := Nat.mul_le_mul_right q hd
    rw [Nat.mul_assoc,Nat.mul_comm j q] at he
    have hjq := Nat.mul_le_mul_right j (show 1 ≤ q by omega)
    rw [one_mul] at hjq
    rw [Nat.add_mul,one_mul]
    omega
  obtain ⟨l,hl,H⟩ := raise_counts m K hslot hm hn
  refine ⟨hN,l,K,hl,?_,?_⟩
  · unfold L at hL
    omega
  · intro i
    have hh := hloc i
    rw [Nat.mul_add,mul_one] at hh
    have he : k i + (K i+1) = q+1 := by dsimp [K]; omega
    refine ⟨hv.trans ((Nat.le_add_right _ _).trans (H i).1),(H i).2,?_⟩
    refine le_trans (b := m i+j*(K i+1)) ?_ (Nat.add_le_add_right (H i).1 _)
    rw [← he]
    dsimp [m]
    exact le_of_eq (by ring)

#print axioms rational_profile
end
end RectangularH3.AxisGraph
