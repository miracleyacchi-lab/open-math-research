import PaperActualPairLabels75
import Mathlib.Algebra.MvPolynomial.Funext
namespace RectangularH3.Paper
section
variable {K : Type*} [Field K] {a b n : ℕ}
abbrev FullPairVar75 (a b n : ℕ) := Fin n × (Fin a ⊕ Fin b)

def labelX75 (r : FullPairVar75 a b n → K) (i : Fin n) : Fin a → K := fun x => r (i,Sum.inl x)
def labelY75 (r : FullPairVar75 a b n → K) (i : Fin n) : Fin b → K := fun y => r (i,Sum.inr y)

def PairConormalsZero75 (r : FullPairVar75 a b n → K) : Prop :=
  ∀ (p q : Fin n), p ≠ q → ∀ (F : (PairCell74 a b → K) →ₗ[K] K),
    (∀ i : Fin n, F (pairProduct74 (labelX75 r i) (labelY75 r i)) = 0) →
    (∀ i : Fin n, i = p ∨ i = q → ∀ y, F (pairProduct74 (labelX75 r i) y) = 0) →
    (∀ i : Fin n, i = p ∨ i = q → ∀ x, F (pairProduct74 x (labelY75 r i)) = 0) →
    F = 0

theorem actual_all_pair_guard75 (ha : 2≤a) (hb : 2≤b) (h : 2+(a-2)*(b-2)≤n) :
    ∃ G : MvPolynomial (FullPairVar75 a b n) K, G ≠ 0 ∧
      ∀ r, MvPolynomial.eval r G ≠ 0 → PairConormalsZero75 r := by
  classical
  let D := {pq : Fin n × Fin n // pq.1 ≠ pq.2}
  have hex (d : D) : ∃ e : MarkedTag75 a b ↪ Fin n,
      ∀ i : Fin 2, e (Sum.inl i) = if i=0 then d.val.1 else d.val.2 :=
    pair_label_embedding75 h d.val.1 d.val.2 d.property
  choose e he using hex
  obtain ⟨G,hG,hguard⟩ := all_pairs_guard75 (K:=K) ha hb e
  refine ⟨G,hG,fun r hr p q hn F ht hx hy => ?_⟩
  let d : D := ⟨(p,q),hn⟩
  have hmark (i : Fin 2) : e d (Sum.inl i) = p ∨ e d (Sum.inl i) = q := by
    rw [he]
    change (if i=0 then p else q)=p ∨ (if i=0 then p else q)=q
    by_cases hi : i=0 <;> simp [hi]
  apply moving_mark_no_conormal75 (r ∘ pairVarMap75 (e d)) (hguard r hr d) F
  · exact fun i y => hx (e d (Sum.inl i)) (hmark i) y
  · exact fun i x => hy (e d (Sum.inl i)) (hmark i) x
  · exact fun g => ht (e d (Sum.inr g))

theorem actual_all_pairs_avoid75 [Infinite K] (ha : 4≤a) (hb : 2≤b) {E : ℕ}
    (hE : E≤2*b) (hn : n+E=a*b)
    (f : MvPolynomial (FullPairVar75 a b n) K) (hf : f ≠ 0) :
    ∃ r, MvPolynomial.eval r f ≠ 0 ∧ PairConormalsZero75 r := by
  obtain ⟨G,hG,h⟩ := actual_all_pair_guard75 (K:=K) (by omega : 2≤a) hb
    (pair_label_capacity75 ha hb hE hn)
  have hnz : ∃ r, MvPolynomial.eval r (G*f) ≠ 0 := by
    by_contra! hz
    apply mul_ne_zero hG hf
    apply MvPolynomial.funext
    intro r
    simpa only [map_zero] using hz r
  obtain ⟨r,hr⟩ := hnz
  rw [map_mul,mul_ne_zero_iff] at hr
  exact ⟨r,hr.2,h r hr.1⟩
end
#print axioms actual_all_pairs_avoid75
end RectangularH3.Paper
