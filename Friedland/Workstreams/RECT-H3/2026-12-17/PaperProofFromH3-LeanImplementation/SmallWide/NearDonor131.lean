import NearCoin131
import NearPacketSizes131
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Local NEAR12 §1 donor plan: count the genuine zero-tail token
occurrences, apportion the complete fixed set complementarily to its
two destinations, and use no search over masks. -/
namespace RectangularH3.SmallWide.Near131
open Finset

theorem tokenWeight_sum {d k : ℕ} (hd : 0 < d) (hk : d < k) :
    (∑ i : Fin d, tokenWeight d k i.val) = k*d := by
  have hterm (i : Fin d) : tokenWeight d k i.val + 2*i.val = d+k-1 := by
    rw [tokenWeight_eq i.isLt hk]
    have hi := i.isLt
    omega
  have htri : 2*(∑ i : Fin d, i.val) = d*(d-1) := by
    rw [Nat.mul_comm 2, Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]
    exact Finset.sum_range_id_mul_two d
  have htotal : (∑ i : Fin d, tokenWeight d k i.val) + d*(d-1) = d*(d+k-1) := by
    rw [← htri, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [hterm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  rw [show d+k-1 = (d-1)+k by omega,Nat.mul_add,Nat.mul_comm d k] at htotal
  omega

abbrev Menu (d n : ℕ) := (Bool × Fin d) ⊕ (Fin n × Fin d)

def menuWeight {d n : ℕ} (extraSize : Fin n → ℕ) : Menu d n → ℕ
  | .inl p => initialWeight d p
  | .inr (k,i) => tokenWeight d (extraSize k) i.val

theorem menuWeight_sum {d n : ℕ} (hd : 0 < d) (k : Fin n → ℕ)
    (hk : ∀ i, d < k i) :
    (∑ i : Menu d n, menuWeight k i) = (d+1+d+2 + ∑ i, k i)*d := by
  rw [Fintype.sum_sum_type,Nat.add_mul]
  congr 1
  · show (∑ i : Bool × Fin d, initialWeight d i) = _
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ i : Fin d, tokenWeight d (d+2) i.val) +
      (∑ i : Fin d, tokenWeight d (d+1) i.val) = _
    rw [tokenWeight_sum hd (by omega : d < d+1),tokenWeight_sum hd (by omega : d < d+2),
      ← Nat.add_mul]
    congr 1
    omega
  · rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact tokenWeight_sum hd (hk i)

private theorem covers_map {I J : Type*} (f : I ↪ J) (v : J → ℕ) (S : Finset I)
    (h : Covers S (v ∘ f)) : Covers (S.map f) v := by
  intro n hn hcap
  rw [Finset.sum_map] at hcap
  obtain ⟨T,hT,hp⟩ := h n hn hcap
  exact ⟨T.map f,Finset.map_subset_map.mpr hT,by simpa only [Finset.sum_map,Function.comp_apply] using hp⟩

theorem menu_coverage {d n : ℕ} (hd : 2 ≤ d) (k : Fin n → ℕ)
    (hk0 : ∀ i, d+1 ≤ k i) (hk1 : ∀ i, k i ≤ 2*d+1) :
    Covers (Finset.univ : Finset (Menu d n)) (menuWeight k) := by
  classical
  let S : Finset (Menu d n) := Finset.univ.map Function.Embedding.inl
  let X : Finset (Menu d n) := Finset.univ.map Function.Embedding.inr
  have hu : S ∪ X = Finset.univ := by ext i; cases i <;> simp [S,X]
  have hdis : Disjoint S X := Finset.disjoint_map_inl_map_inr _ _
  obtain ⟨hcov,hsize⟩ := initial_tokens hd
  have hcov' : Covers S (menuWeight k) := covers_map Function.Embedding.inl _ _ hcov
  have hsize' : 3*d+3 ≤ ∑ i ∈ S, menuWeight k i := by
    rw [show S = Finset.univ.map Function.Embedding.inl from rfl,Finset.sum_map]
    exact hsize
  rw [← hu]
  apply extend_packets d hcov' hsize' hdis
  intro i hi
  obtain ⟨⟨p,j⟩,_,rfl⟩ := Finset.mem_map.mp hi
  exact (tokenWeight_large_bound j.isLt (hk0 p) (hk1 p)).2

/-- All derivative deliveries are obtained by assigning genuine token
occurrences to exactly one destination. The remaining packets are
constructed from equation (2); no arithmetic enumeration is needed. -/
theorem donor_split {d w z y : ℕ}
    (hd : 2 ≤ d) (hw : d+2 ≤ w)
    (hfit : z ⌈/⌉ w ≤ z/(d+1))
    (hlo : 2 ≤ y) (hhi : y+2 ≤ (d+1+d+2+z)*d) :
    ∃ (k : Fin (z/(d+1)) → ℕ) (secondary : Finset (Menu d (z/(d+1)))),
      (∑ i, k i) = z ∧
      (∀ i, d+1 ≤ k i ∧ k i ≤ w ∧ k i ≤ 2*d+1) ∧
      (∑ i ∈ secondary, menuWeight k i) = y ∧
      (∑ i ∈ secondaryᶜ, menuWeight k i) = (d+1+d+2+z)*d-y := by
  obtain ⟨k,hk,hr⟩ := remaining_packet_sizes (show 0 < w by omega) hfit
  have hall := menuWeight_sum (by omega : 0 < d) k (fun i => by have hh := (hr i).1; omega)
  rw [hk] at hall
  obtain ⟨S,_,hs⟩ := menu_coverage hd k (fun i => (hr i).1) (fun i => (hr i).2.2)
    y hlo (by rw [hall]; exact hhi)
  have hboth := Finset.sum_add_sum_compl S (menuWeight k)
  rw [hs,hall] at hboth
  exact ⟨k,S,hk,hr,hs,by omega⟩

#print axioms tokenWeight_sum
#print axioms menu_coverage
#print axioms donor_split
end RectangularH3.SmallWide.Near131
