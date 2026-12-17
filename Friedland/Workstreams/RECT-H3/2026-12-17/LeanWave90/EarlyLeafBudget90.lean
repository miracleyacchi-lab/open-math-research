import EarlyLeafBalance68
import EarlyChosenMargins89

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
open EarlyResidue47

theorem leaf_debit_capacity90 {G I : Type*} [Fintype G] {k : Nat}
    (seat : G ↪ I × Fin k) (c : G → ℤ) (B : ℤ) (hB : 0≤B)
    (hc : ∀ g, c g ≤ B) (i : I) :
    leafDebit (fun g => (seat g).1) c i ≤ (k : ℤ)*B := by
  classical
  let T := (Finset.univ : Finset G).filter fun g => (seat g).1=i
  have hcard : T.card ≤ k := by
    have h := Finset.card_le_card_of_injOn (s:=T) (t:=(Finset.univ : Finset (Fin k)))
      (fun g => (seat g).2) (fun g _ => Finset.mem_univ _)
      (fun g hg g' hg' he => seat.injective (Prod.ext
        (((Finset.mem_filter.mp hg).2).trans ((Finset.mem_filter.mp hg').2).symm) he))
    simpa only [Finset.card_univ,Fintype.card_fin] using h
  calc
    _ = ∑ g ∈ T, c g := by rw [leafDebit,Finset.sum_filter]
    _ ≤ ∑ _g ∈ T, B := Finset.sum_le_sum (fun g _ => hc g)
    _ = (T.card : ℤ)*B := by simp
    _ ≤ _ := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard) hB

/-- For exact balanced initial margins, the actual leaf-seat capacity
guarantees the after-leaf congruence and the required path lower margins. -/
theorem leaf_path_budget90 {n a : Nat} (paired : Fin n ↪ Fin a)
    [DecidablePred (fun j : Fin a => j∈Set.range paired)]
    (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a))
    (S : Fin n → ℤ) (Q : Fin a → ℤ) {P : ℤ} (hP : 0<P)
    (balance : (∑ i, S i) = ∑ j, Q j)
    (hS : ∀ i, ((leafCap n a : ℤ)+2)*(2*P-1)≤S i)
    (hQ : ∀ j, 2*(2*P-1)≤Q j) :
    ∃ T : Fin n → ℤ,
      ((∑ i ∈ Finset.range n, finMargin89 T i) ≡
        (∑ i ∈ Finset.range n, finMargin89 (Q ∘ paired) i) [ZMOD P]) ∧
      (∀ i, 2*(2*P-1)≤T i) ∧ (∀ i, 2*(2*P-1)≤Q (paired i)) := by
  classical
  let T := fun i => S i - leafDebit (fun g => (leaves g).1) (fun g => charge P (Q g.val)) i
  have hb : 0≤2*P-1 := by omega
  refine ⟨T,?_,?_,fun i => hQ (paired i)⟩
  · have he (V : Fin n → ℤ) : (∑ i : Fin n, V i) =
        ∑ i ∈ Finset.range n, finMargin89 V i := by
      have h := Fin.sum_univ_eq_sum_range (fun i : Nat => finMargin89 V i) n
      simpa only [finMargin_val89] using h
    rw [← he,← he]
    exact leaf_paid_balance paired (fun g => (leaves g).1) S Q P balance
  · intro i
    have hcap := leaf_debit_capacity90 leaves (fun g => charge P (Q g.val)) _ hb (fun g => by
      rcases charge_range hP (Q g.val) with h|h
      · exact h.symm ▸ hb
      · exact h.2) i
    have hi := hS i
    rw [add_mul] at hi
    dsimp only [T]
    omega

#print axioms leaf_path_budget90
end RectangularH3.EarlyTransport46
