import EarlyLegalPath65
import EarlyResiduePath47

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Align the signed charges with a genuine open path and its permitted leaves.
At each vertex the remainder is a nonnegative multiple of the packet modulus.
The preliminary lower margins and subsequent transport are separate gates. -/
theorem physical_residue_path66 {n a : ℕ} (hn : 4≤n) (ha : 8≤a) (hna : n≤a)
    (own : Fin n ↪ Fin a) (s t : ℕ → ℤ) {P : ℤ} (hP : 0<P)
    (balance : (∑ i ∈ Finset.range n, s i) ≡ (∑ i ∈ Finset.range n, t i) [ZMOD P])
    (hs : ∀ i : Fin n, 2*(2*P-1)≤s i)
    (ht : ∀ i : Fin n, 2*(2*P-1)≤t i) :
    ∃ (paired : Fin n ↪ Fin a) (e : ℕ → ℤ),
      (∀ i, cyclicAllowed own (fullSuccessor own) i (paired i)) ∧
      (∀ (i : Fin n) (hi : i.val+1<n),
        cyclicAllowed own (fullSuccessor own) ⟨i.val+1,hi⟩ (paired i)) ∧
      e 0=0 ∧ e (2*n)=0 ∧
      (∀ k, e k=0 ∨ (P≤e k ∧ e k≤2*P-1)) ∧
      (∀ i : Fin n, 0≤s i-(e (2*i.val)+e (2*i.val+1)) ∧
        P ∣ s i-(e (2*i.val)+e (2*i.val+1))) ∧
      (∀ i : Fin n, 0≤t i-(e (2*i.val+1)+e (2*i.val+2)) ∧
        P ∣ t i-(e (2*i.val+1)+e (2*i.val+2))) ∧
      ∃ leaves : {g : Fin a // g∉Set.range paired} ↪ Fin n × Fin (leafCap n a),
        ∀ g, cyclicAllowed own (fullSuccessor own) (leaves g).1 g.val := by
  obtain ⟨paired,hown,hnext,leaves,hL⟩ := physical_open_path hn ha hna own
  obtain ⟨e,h0,hn',hb,hdiv⟩ := EarlyResidue47.residue_path s t n hP balance
  refine ⟨paired,e,hown,hnext,h0,hn',hb,?_,?_,leaves,hL⟩
  · intro i
    refine ⟨EarlyResidue47.residue_nonnegative hP (hb _) (hb _) (hs i),?_⟩
    simpa only [EarlyResidue47.vertex_even] using hdiv (2*i.val)
  · intro i
    refine ⟨EarlyResidue47.residue_nonnegative hP (hb _) (hb _) (ht i),?_⟩
    simpa only [EarlyResidue47.vertex_odd] using hdiv (2*i.val+1)

#print axioms physical_residue_path66
end RectangularH3.EarlyTransport46
