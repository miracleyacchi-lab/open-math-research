import GF5FactoredData

/-! Small linear identities for a checked splitting and for the donor
projected arm matrix. -/
namespace RectangularH3.GF5
open Matrix

theorem flatCols_mulVec {m n k : ℕ} (A : Mat m n) (S : Mat m k) (v : Fin (n+k) → F) :
    (flatCols A S).mulVec v =
      A.mulVec (fun t => v (finSumFinEquiv (.inl t))) +
      S.mulVec (fun t => v (finSumFinEquiv (.inr t))) := by
  let e : Fin n ⊕ Fin k ≃ Fin (n+k) := finSumFinEquiv
  funext q
  change (∑ t, ((e.symm t).elim (A q) (S q))*v t) = _
  rw [← e.sum_comp,Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem split_fill {m n e : ℕ} (A : Mat m n) (Q : Mat e m) (S : Mat m e)
    (B : Mat (n+e) m) (h₀ : Q*A=0) (h₁ : Q*S=1) (h₂ : flatCols A S*B=1)
    (x : Fin m → F) (hx : Q.mulVec x=0) : ∃ w, A.mulVec w=x := by
  let w := B.mulVec x
  have he : (flatCols A S).mulVec w=x := by
    rw [show w=B.mulVec x from rfl,Matrix.mulVec_mulVec,h₂,Matrix.one_mulVec]
  rw [flatCols_mulVec] at he
  let u (i : Fin n) := w (finSumFinEquiv (.inl i))
  let v (j : Fin e) := w (finSumFinEquiv (.inr j))
  change A.mulVec u + S.mulVec v=x at he
  have hQ := congrArg Q.mulVec he
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    h₀,h₁,Matrix.zero_mulVec,Matrix.one_mulVec,zero_add,hx] at hQ
  rw [hQ,Matrix.mulVec_zero,add_zero] at he
  exact ⟨u,he⟩

theorem donor_mulVec {a b c r d e : ℕ} (Z : Mat d c) (H : Fin c → Mat 2 e)
    (G : Fin r → Mat e (a+b)) (tag : Fin c ⊕ Fin d ≃ Fin r)
    (u : Fin (d*(a+b)) → F) (k : Fin c) (j : Fin 2) :
    (donor Z H G tag).mulVec u (finProdFinEquiv (k,j)) =
      (H k).mulVec (∑ t : Fin d, Z t k •
        (G (tag (.inr t))).mulVec (fun l => u (finProdFinEquiv (t,l)))) j := by
  classical
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let p : Fin d × Fin (a+b) ≃ Fin (d*(a+b)) := finProdFinEquiv
  change (∑ l : Fin (d*(a+b)), (donor Z H G tag) (finProdFinEquiv (k,j)) l * u l) = _
  rw [← p.sum_comp,Fintype.sum_prod_type]
  simp only [donor,Matrix.of_apply,p,Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by ring)

theorem arm_mulVec {a b r : ℕ} (X : Mat r a) (Y : Mat r b) (t : Fin r)
    (v : Fin (a+b) → F) (i : Fin a) (j : Fin b) :
    (arm X Y t).mulVec v (finProdFinEquiv (i,j)) =
      Y t j * v (finSumFinEquiv (.inl i)) + X t i * v (finSumFinEquiv (.inr j)) := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  change (∑ s, arm X Y t (finProdFinEquiv (i,j)) s * v s) = _
  rw [← e.sum_comp,Fintype.sum_sum_type]
  simp only [arm,Matrix.of_apply,e,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  simp [ite_mul]

#print axioms split_fill
#print axioms donor_mulVec
#print axioms arm_mulVec
end RectangularH3.GF5
