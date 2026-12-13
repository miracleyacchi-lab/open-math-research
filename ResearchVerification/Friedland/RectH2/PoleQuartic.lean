import ResearchVerification.Friedland.RectH2.PoleInterpolation

/-! Original b2e8c89068627f75458d57a1ae0e8d33caf1e936,
partial-laurent-pole-repair-moving-ratios/PROOF.md §4; canonical
unbalanced-chain-complete-h2-paper/PROOF.md §5.
The monic quartics on the high right groups must take prescribed
nonzero values at two or three poles. Their roots must be simple,
nonzero and disjoint from the already selected nodes.
This proves the original finite-exception argument over ℂ.
It is not yet the actual right evaluation matrix prescription. -/
namespace ResearchVerification.Friedland.RectH2.PoleQuartic

open scoped BigOperators
open Polynomial

/-- The original one-parameter deformation. If the perturbation
polynomial and the base polynomial have no common root, and the
Wronskian is nonzero, there are only finitely many parameters
with a repeated root or a root in the finite forbidden set. -/
theorem avoid_bad_parameters (F N : Polynomial ℂ)
    (hcoprime : ∀ x : ℂ, N.eval x = 0 → F.eval x ≠ 0)
    (hW : F.derivative*N-F*N.derivative ≠ 0)
    (S : Set ℂ) (hS : S.Finite) :
    ∃ t : ℂ, (∀ x ∈ S, (F+Polynomial.C t*N).eval x ≠ 0) ∧
      (∀ x : ℂ, (F+Polynomial.C t*N).eval x = 0 →
        (F+Polynomial.C t*N).derivative.eval x ≠ 0) := by
  classical
  let W := F.derivative*N-F*N.derivative
  let bad (x : ℂ) := -F.eval x/N.eval x
  have hcrit : Set.Finite {x : ℂ | Polynomial.IsRoot W x} :=
    Polynomial.finite_setOfPred_isRoot hW
  have hfinite : (bad '' ({x : ℂ | Polynomial.IsRoot W x} ∪ S)).Finite :=
    (hcrit.union hS).image bad
  obtain ⟨t,ht⟩ := hfinite.exists_notMem
  have ht_eq (x : ℂ) (hx : (F+Polynomial.C t*N).eval x = 0) :
      N.eval x ≠ 0 ∧ t = bad x := by
    have he : F.eval x+t*N.eval x=0 := by
      simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using hx
    have hn : N.eval x ≠ 0 := by
      intro hz
      have H := hcoprime x hz
      rw [hz,mul_zero,add_zero] at he
      exact H he
    refine ⟨hn,?_⟩
    change t = -F.eval x/N.eval x
    apply (eq_div_iff hn).mpr
    linear_combination he
  refine ⟨t,?_,?_⟩
  · intro x hx hzero
    obtain ⟨_,he⟩ := ht_eq x hzero
    exact ht ⟨x,Or.inr hx,he.symm⟩
  · intro x hzero hder
    obtain ⟨_,he⟩ := ht_eq x hzero
    have h0 : F.eval x+t*N.eval x=0 := by
      simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using hzero
    have h1 : F.derivative.eval x+t*N.derivative.eval x=0 := by
      simpa only [Polynomial.derivative_add,Polynomial.derivative_C_mul,
        Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] using hder
    have hroot : Polynomial.IsRoot W x := by
      change W.eval x=0
      simp only [W,Polynomial.eval_sub,Polynomial.eval_mul]
      linear_combination N.eval x*h1-N.derivative.eval x*h0
    exact ht ⟨x,Or.inl hroot,he.symm⟩

/-- Monic quartic interpolation with no repeated or forbidden root.
The two- and three-pole constructions of the original proof are
the cases n=2 and n=3. The polynomial X^4 plus the degree<n
interpolant matches the required values; adding t times the nodal
polynomial leaves all pole values and the leading coefficient
unchanged. Nonzero values force the Wronskian to be nonzero at
a pole, so no appeal to a generic independent-root assumption. -/
theorem prescribed_quartic (n : ℕ) (hn : 0 < n) (hn3 : n ≤ 3)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (v : Fin n → ℂ) (hv : ∀ i, v i ≠ 0)
    (S : Set ℂ) (hS : S.Finite) :
    ∃ f : Polynomial ℂ, f.Monic ∧ f.natDegree=4 ∧
      (∀ i, f.eval (lam i)=v i) ∧
      (∀ x ∈ S, f.eval x ≠ 0) ∧
      (∀ x : ℂ, f.eval x=0 → f.derivative.eval x ≠ 0) := by
  classical
  let H := Lagrange.interpolate Finset.univ lam (fun i => v i-(lam i)^4)
  let F := (Polynomial.X : Polynomial ℂ)^4+H
  let N := Lagrange.nodal Finset.univ lam
  have hH : H.natDegree ≤ n-1 := by
    change (Lagrange.interpolate Finset.univ lam
      (fun i => v i-(lam i)^4)).natDegree ≤ n-1
    rw [Lagrange.interpolate_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C,zero_add,Lagrange.natDegree_basis hlam.injOn hi]
    simp
  have hX : ((Polynomial.X : Polynomial ℂ)^4).natDegree=4 := by simp
  have hLt : H.natDegree < ((Polynomial.X : Polynomial ℂ)^4).natDegree := by
    rw [hX]
    omega
  have hFmonic : F.Monic :=
    (Polynomial.monic_X_pow 4).add_of_left (Polynomial.degree_lt_degree hLt)
  have hFd : F.natDegree=4 := by
    change ((Polynomial.X : Polynomial ℂ)^4+H).natDegree=4
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hLt,hX]
  have hNd : N.natDegree=n := by simp [N]
  have hFeval (i : Fin n) : F.eval (lam i)=v i := by
    have h := Lagrange.eval_interpolate_at_node
      (r:=fun j => v j-(lam j)^4) hlam.injOn (Finset.mem_univ i)
    simp only [F,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X]
    change (lam i)^4+H.eval (lam i)=v i
    change H.eval (lam i)=v i-(lam i)^4 at h
    rw [h]
    ring
  have hNeval (i : Fin n) : N.eval (lam i)=0 :=
    Lagrange.eval_nodal_at_node (v:=lam) (Finset.mem_univ i)
  have hNder (i : Fin n) : N.derivative.eval (lam i) ≠ 0 := by
    change (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) ≠ 0
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i)]
    apply Lagrange.eval_nodal_not_at_node
    intro j hj he
    exact (Finset.mem_erase.mp hj).1 (hlam he).symm
  have hcoprime (x : ℂ) (hx : N.eval x=0) : F.eval x ≠ 0 := by
    have hex : ∃ i : Fin n, x=lam i := by
      by_contra! h
      have H' : N.eval x ≠ 0 := by
        apply Lagrange.eval_nodal_not_at_node
        intro i _
        exact h i
      exact H' hx
    obtain ⟨i,rfl⟩ := hex
    rw [hFeval]
    exact hv i
  have hW : F.derivative*N-F*N.derivative ≠ 0 := by
    intro he
    let i : Fin n := ⟨0,hn⟩
    have hh := congrArg (Polynomial.eval (lam i)) he
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_zero,
      hNeval,mul_zero,hFeval,zero_sub] at hh
    exact (mul_ne_zero (hv i) (hNder i)) (neg_eq_zero.mp hh)
  obtain ⟨t,havoid,hsimple⟩ := avoid_bad_parameters F N hcoprime hW S hS
  have hsmall : (Polynomial.C t*N).natDegree < F.natDegree := by
    have H' : (Polynomial.C t*N).natDegree ≤ n :=
      Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C,hNd,zero_add])
    omega
  refine ⟨F+Polynomial.C t*N,
    hFmonic.add_of_left (Polynomial.degree_lt_degree hsmall),?_,?_,havoid,hsimple⟩
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hsmall,hFd]
  · intro i
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      hFeval,hNeval,mul_zero,add_zero]

#print axioms avoid_bad_parameters
#print axioms prescribed_quartic
end ResearchVerification.Friedland.RectH2.PoleQuartic
