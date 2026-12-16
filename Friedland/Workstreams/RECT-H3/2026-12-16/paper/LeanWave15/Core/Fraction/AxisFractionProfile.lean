import AxisMultiProfile

/-! An explicit family of non-integral Gale profiles. With d=g*h and
L≥dq+g, h relations buy (q+1)h+1 labels, including the extra shared
label. The integral budgets of the individual rows need not close. -/
namespace RectangularH3.AxisGraph
noncomputable section
variable {a b d q g h : ℕ}

theorem bounded_counts {K f u : ℕ} (hc : K ≤ f*u) :
    ∃ k : Fin f → ℕ, (∑ i, k i) = K ∧ ∀ i, k i ≤ u := by
  obtain ⟨e⟩ : Nonempty (Fin K ↪ Fin f × Fin u) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let k (i : Fin f) := Fintype.card {t : Fin K // (e t).1 = i}
  refine ⟨k, ?_, ?_⟩
  · simpa only [Fintype.card_sigma,Fintype.card_fin,k] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun t : Fin K => (e t).1))
  · intro i
    let f' : {t : Fin K // (e t).1 = i} ↪ Fin u :=
      ⟨fun t => (e t.val).2,fun j l h =>
        Subtype.ext (e.injective (Prod.ext (j.property.trans l.property.symm) h))⟩
    simpa only [k,Fintype.card_fin] using Fintype.card_le_of_embedding f'

theorem fraction_room (hg : 2 ≤ g) (hd : d = g*h) (hq : h+2 ≤ q) :
    q+1-g ≤ (d+1)*((q-1)/(h+1)) := by
  let v := (q-1)/(h+1)
  have hv : 1 ≤ v := (Nat.le_div_iff_mul_le (by omega : 0<h+1)).mpr (by omega)
  have hd' : 2*h ≤ d := hd ▸ Nat.mul_le_mul_right h hg
  have h1 := Nat.mul_le_mul_right v hd'
  have h2 := Nat.mul_le_mul_left h hv
  have he : (q-1)%(h+1) + (h+1)*v = q-1 := Nat.mod_add_div _ _
  have hr := Nat.mod_lt (q-1) (by omega : 0<h+1)
  change q+1-g ≤ (d+1)*v
  rw [Nat.add_mul,one_mul]
  rw [Nat.add_mul,one_mul] at he
  rw [Nat.mul_assoc] at h1
  rw [mul_one] at h2
  omega

theorem fraction_profile (ha : 4 ≤ a) (hg : 2 ≤ g) (hd : d = g*h)
    (hL : d*q+g ≤ L a b) (hq : h+2 ≤ q) (hsmall : g ≤ q+1)
    (hN : (q+1)*h+1 ≤ b) :
    Profile a b d ((q+1)*h+1) h := by
  obtain ⟨k,hk,hcap⟩ := bounded_counts (fraction_room hg hd hq)
  let m (i : Fin (d+1)) := 1 + k i * h
  let K (i : Fin (d+1)) := q - k i
  have hloc (i : Fin (d+1)) : k i*(h+1) ≤ q-1 :=
    (Nat.le_div_iff_mul_le (by omega : 0<h+1)).mp (hcap i)
  have hslot (i : Fin (d+1)) : m i ≤ K i := by
    have he := hloc i
    rw [Nat.mul_add,mul_one] at he
    dsimp [m,K]
    omega
  refine ⟨hN,m,K,?_,?_,?_⟩
  · simp only [m,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one,← Finset.sum_mul,hk]
    have he : (q+1-g)*h + g*h = (q+1)*h := by
      rw [← Nat.add_mul,Nat.sub_add_cancel hsmall]
    omega
  · have he : (∑ i, K i) + (∑ i, k i) = ∑ _ : Fin (d+1), q := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hh := hloc i
      rw [Nat.mul_add,mul_one] at hh
      exact Nat.sub_add_cancel (by omega)
    rw [hk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      Nat.add_mul,one_mul] at he
    unfold L at hL
    omega
  · intro i
    refine ⟨by dsimp [m];omega,hslot i,?_⟩
    have hh := hloc i
    rw [Nat.mul_add,mul_one] at hh
    have he : k i + (K i+1) = q+1 := by dsimp [K]; omega
    rw [← he]
    dsimp [m]
    exact le_of_eq (by ring)

#print axioms fraction_profile
end
end RectangularH3.AxisGraph
