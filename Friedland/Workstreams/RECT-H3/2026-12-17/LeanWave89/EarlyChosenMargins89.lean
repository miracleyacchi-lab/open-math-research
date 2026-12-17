import EarlyResiduePath47
import EarlyLegalPath65

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def finMargin89 {n : ℕ} (S : Fin n → ℤ) (i : ℕ) : ℤ :=
  if h : i<n then S ⟨i,h⟩ else 0

@[simp] theorem finMargin_val89 {n : ℕ} (S : Fin n → ℤ) (i : Fin n) :
    finMargin89 S i.val = S i := by
  simp [finMargin89,i.isLt]

/-- Evaluate the receiver cost only after choosing the actual physical path.
The callback supplies the source margins after fixing the legal leaves. -/
theorem physical_receiver_residue89 {n a : ℕ} (hn : 4≤n) (ha : 8≤a) (hna : n≤a)
    (own : Fin n ↪ Fin a) (Q : Fin a → ℤ) {P : ℤ} (hP : 0<P)
    (budget : ∀ (paired : Fin n ↪ Fin a)
      (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a)),
      (∀ i, cyclicAllowed own (fullSuccessor own) i (paired i)) →
      (∀ (i : Fin n) (hi : i.val+1<n),
        cyclicAllowed own (fullSuccessor own) ⟨i.val+1,hi⟩ (paired i)) →
      (∀ g, cyclicAllowed own (fullSuccessor own) (leaves g).1 g.val) →
      ∃ S : Fin n → ℤ,
        ((∑ i ∈ Finset.range n, finMargin89 S i) ≡
          (∑ i ∈ Finset.range n, finMargin89 (Q ∘ paired) i) [ZMOD P]) ∧
        (∀ i, 2*(2*P-1)≤S i) ∧ (∀ i, 2*(2*P-1)≤Q (paired i))) :
    ∃ (paired : Fin n ↪ Fin a)
      (leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a))
      (S : Fin n → ℤ) (e : ℕ → ℤ),
      (∀ i, cyclicAllowed own (fullSuccessor own) i (paired i)) ∧
      (∀ (i : Fin n) (hi : i.val+1<n),
        cyclicAllowed own (fullSuccessor own) ⟨i.val+1,hi⟩ (paired i)) ∧
      (∀ g, cyclicAllowed own (fullSuccessor own) (leaves g).1 g.val) ∧
      e 0=0 ∧ e (2*n)=0 ∧
      (∀ k, e k=0 ∨ (P≤e k ∧ e k≤2*P-1)) ∧
      (∀ i : Fin n, 0≤S i-(e (2*i.val)+e (2*i.val+1)) ∧
        P ∣ S i-(e (2*i.val)+e (2*i.val+1))) ∧
      (∀ i : Fin n, 0≤Q (paired i)-(e (2*i.val+1)+e (2*i.val+2)) ∧
        P ∣ Q (paired i)-(e (2*i.val+1)+e (2*i.val+2))) := by
  obtain ⟨paired,hown,hnext,leaves,hL⟩ := physical_open_path hn ha hna own
  obtain ⟨S,bal,hS,hQ⟩ := budget paired leaves hown hnext hL
  obtain ⟨e,h0,hend,hb,hdiv⟩ :=
    EarlyResidue47.residue_path (finMargin89 S) (finMargin89 (Q ∘ paired)) n hP bal
  refine ⟨paired,leaves,S,e,hown,hnext,hL,h0,hend,hb,?_,?_⟩
  · intro i
    refine ⟨EarlyResidue47.residue_nonnegative hP (hb _) (hb _) (hS i),?_⟩
    simpa only [EarlyResidue47.vertex_even,finMargin_val89] using hdiv (2*i.val)
  · intro i
    refine ⟨EarlyResidue47.residue_nonnegative hP (hb _) (hb _) (hQ i),?_⟩
    simpa only [EarlyResidue47.vertex_odd,finMargin_val89,Function.comp_apply] using
      hdiv (2*i.val+1)

#print axioms physical_receiver_residue89
end RectangularH3.EarlyTransport46
