import FBRadixProduct
open scoped BigOperators
namespace RectangularH3.FBOriginalV24

/-- The packed integer D=I+pQ is recovered by a row-level identity, so
    no pairwise modular-residue verification is necessary. -/
theorem packNat_scaled_identity (B p : Nat) {n : Nat} (v : Fin n→Nat) (i : Fin n) :
    packNat B (fun j => p*v j+(if i=j then 1 else 0)) = p*packNat B v+B^i.val := by
  unfold packNat
  simp only [Nat.add_mul,Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_assoc]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

/-- Use fixed exact row packings of low-width inverse and quotient digits.
    Literal PC and PQ are checked once per row; the product and diagonal
    identity are exact Nat equations. This avoids large per-digit cap and
    residue checks, while still verifying the actual modular inverse. -/
theorem radix_inverse_packed_quotient {n p : Nat} (B capA capC qcap : Nat)
    (A C Q : Fin n→Fin n→Nat) (PC PQ : Fin n→Nat)
    (pos : 0<B) (hcap : n*capA*capC<B)
    (ha : ∀ i j,A i j≤capA) (hc : ∀ i j,C i j≤capC)
    (hq : ∀ i j,Q i j≤qcap) (qbound : p*qcap+1<B)
    (pc : ∀ i,PC i=packNat B (C i))
    (pq : ∀ i,PQ i=packNat B (Q i))
    (test : ∀ i,(∑ k,A i k*PC k)=p*PQ i+B^i.val) :
    natZMatrix p A * natZMatrix p C = 1 := by
  apply radix_modular_inverse B capA capC A C Q PC (fun i=>p*PQ i+B^i.val)
     pos hcap ha hc
  · intro i j
    have e : (if i=j then 1 else 0 : Nat) ≤ 1 := by split <;> omega
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left p (hq i j)) e) qbound
  · exact pc
  · intro i
    rw [pq,packNat_scaled_identity]
  · exact test

#print axioms packNat_scaled_identity
#print axioms radix_inverse_packed_quotient
end RectangularH3.FBOriginalV24
