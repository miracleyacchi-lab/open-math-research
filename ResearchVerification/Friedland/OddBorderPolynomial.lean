import Mathlib

/-! Polynomial elimination for the odd first-axis width-two border.
The actual divided differences are retained. A nonzero polynomial of
degree < 2s cannot vanish at 2s distinct other heads. High-degree
reserved coefficients vanish first; the low coefficients give exactly
the coupled-coordinate relation. -/

namespace ResearchVerification.Friedland.OddBorderPolynomial

open Polynomial
open scoped BigOperators

noncomputable def dd (t : ℂ) : ℕ → Polynomial ℂ
  | 0 => 0
  | n+1 => X * dd t n + C (t^n)

theorem dd_eval (t x : ℂ) (n : ℕ) :
    (x-t)*(dd t n).eval x = x^n-t^n := by
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    simp only [dd,eval_add,eval_mul,eval_X,eval_C,pow_succ]
    calc
      _ = x*((x-t)*(dd t n).eval x)+(x-t)*t^n := by ring
      _ = _ := by rw [ih]; ring

theorem dd_coeff (t : ℂ) (n k : ℕ) :
    (dd t n).coeff k = if k<n then t^(n-1-k) else 0 := by
  induction n generalizing k with
  | zero => simp [dd]
  | succ n ih =>
    cases k with
    | zero =>
      rw [dd,coeff_add,coeff_X_mul_zero,zero_add,coeff_C]
      simp
    | succ k =>
      rw [dd,coeff_add,coeff_X_mul,ih]
      have he : n-1-k = n+1-1-(k+1) := by omega
      simp only [coeff_C,Nat.succ_ne_zero,if_false,add_zero,Nat.succ_lt_succ_iff,he]

noncomputable def shifted (t : ℂ) (n : ℕ) : Polynomial ℂ :=
  (X+C t)*dd t n

theorem shifted_coeff_zero (t : ℂ) (n : ℕ) (hn : 0<n) :
    (shifted t n).coeff 0 = t^n := by
  rw [shifted,add_mul,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_mul,dd_coeff,if_pos hn]
  rw [Nat.sub_zero,← pow_succ',show n-1+1=n by omega]

theorem shifted_coeff_succ (t : ℂ) (n k : ℕ) :
    (shifted t n).coeff (k+1) =
      (if k<n then t^(n-1-k) else 0) +
        t*(if k+1<n then t^(n-1-(k+1)) else 0) := by
  simp [shifted,add_mul,dd_coeff]

theorem shifted_above (t : ℂ) (n k : ℕ) (h : n<k) :
    (shifted t n).coeff k = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  rw [shifted_coeff_succ]
  simp [show ¬j<n by omega,show ¬j+1<n by omega]

theorem shifted_top (t : ℂ) (n : ℕ) (h : 0<n) :
    (shifted t n).coeff n=1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rw [shifted_coeff_succ]
  simp

/-- A finite triangular family, indexed by distinct top coefficients. -/
theorem triangular_zero {I : Type*} [Fintype I]
    (d : I → ℕ) (hd : Function.Injective d)
    (f : I → ℂ) (P : I → Polynomial ℂ) (Q : Polynomial ℂ)
    (hdiag : ∀ i, (P i).coeff (d i)=1)
    (habove : ∀ i k, d i<k → (P i).coeff k=0)
    (hQ : ∀ i, Q.coeff (d i)=0)
    (h : Q+∑ i, C (f i)*P i=0) : f=0 := by
  classical
  by_contra hn
  have hne : ∃ i, f i≠0 := by
    by_contra! he
    exact hn (funext he)
  let S := Finset.univ.filter (fun i : I => f i≠0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨i,by simp [S,hi]⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S d hs
  have hfi : f i≠0 := (Finset.mem_filter.mp hi).2
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff (d i)) h
  simp only [coeff_add,finsetSum_coeff,coeff_C_mul,coeff_zero,hQ,zero_add] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · exact hfi (by simpa [hdiag] using hcoeff)
  · intro j _ hj
    by_cases hf : f j=0
    · simp [hf]
    · have hjS : j∈S := by simp [S,hf]
      have hlt : d j<d i := lt_of_le_of_ne (hmax j hjS)
        (fun he => hj (hd he))
      simp [habove j _ hlt]
  · intro him
    exact (him (Finset.mem_univ i)).elim

noncomputable def low (s : ℕ) (t c pstar qstar : ℂ) (p : Fin (s-1) → ℂ) :
    Polynomial ℂ :=
  C c*(X+C t) + C pstar + C qstar*shifted t 3 +
    ∑ b, C (p b)*dd t (b.val+3)

noncomputable def equation (s : ℕ) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) : Polynomial ℂ :=
  low s t c pstar qstar p + ∑ b, C (q b)*shifted t (s+1+b.val)

theorem low_above (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p : Fin (s-1) → ℂ) (k : ℕ) (hk : s<k) :
    (low s t c pstar qstar p).coeff k=0 := by
  simp only [low,coeff_add,coeff_C_mul,finsetSum_coeff]
  have hk0 : k≠0 := by omega
  have hk1 : k≠1 := by omega
  simp only [coeff_X,coeff_C,hk0,hk1,if_false,add_zero,mul_zero,zero_add,
    shifted_above t 3 k (by omega : 3<k)]
  apply Finset.sum_eq_zero
  intro b _
  have hlt := b.isLt
  simp [dd_coeff,show ¬k<b.val+3 by omega]

theorem equation_above (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (k : ℕ) (hk : 2*s-1<k) :
    (equation s t c pstar qstar p q).coeff k=0 := by
  simp only [equation,coeff_add,finsetSum_coeff,coeff_C_mul,
    low_above s hs t c pstar qstar p k (by omega : s<k),zero_add]
  apply Finset.sum_eq_zero
  intro b _
  have hb := b.isLt
  rw [shifted_above t _ _ (by omega),mul_zero]

/-- Root-count argument for the actual 2s other heads, with no
assumption of generic independence. -/
theorem equation_zero_of_roots (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (nodes : Fin (2*s) → ℂ)
    (hinj : Function.Injective nodes)
    (hroots : ∀ i, (equation s t c pstar qstar p q).eval (nodes i)=0) :
    equation s t c pstar qstar p q=0 := by
  classical
  let P := equation s t c pstar qstar p q
  have hdeg : P.natDegree ≤ 2*s-1 :=
    natDegree_le_iff_coeff_eq_zero.mpr (equation_above s hs t c pstar qstar p q)
  by_contra hP
  let S : Finset ℂ := Finset.univ.map ⟨nodes,hinj⟩
  have hS : S ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    apply Multiset.mem_toFinset.mpr
    exact (mem_roots hP).mpr (hroots i)
  have H := (Finset.card_le_card hS).trans
    ((Multiset.toFinset_card_le P.roots).trans (card_roots' P))
  have hcard : S.card=2*s := by simp [S]
  omega

/-- The high reserved coefficients disappear before the coupled
coordinate is examined. The relation pstar=t^3*qstar is necessary,
and becomes sufficient for eliminating all reserve terms once both
coupled coordinates are killed. -/
theorem coupled_relation (s : ℕ) (hs : 3 ≤ s) (t c pstar qstar : ℂ)
    (p q : Fin (s-1) → ℂ) (h : equation s t c pstar qstar p q=0) :
    q=0 ∧ pstar=t^3*qstar := by
  have hq : q=0 := by
    apply triangular_zero (fun b : Fin (s-1) => s+1+b.val)
      (fun i j h => Fin.ext (by omega)) q (fun b => shifted t (s+1+b.val))
      (low s t c pstar qstar p)
    · intro b
      exact shifted_top t _ (by omega)
    · intro b k hk
      exact shifted_above t _ _ hk
    · intro b
      exact low_above s hs t c pstar qstar p _ (by omega)
    · exact h
  have hlow : low s t c pstar qstar p=0 := by simpa [equation,hq] using h
  have h0 := congrArg (fun P : Polynomial ℂ => P.coeff 0) hlow
  have h1 := congrArg (fun P : Polynomial ℂ => P.coeff 1) hlow
  simp only [low,coeff_add,coeff_C_mul,finsetSum_coeff,coeff_zero] at h0 h1
  simp [dd_coeff,shifted_coeff_zero] at h0
  simp [dd_coeff,shifted_coeff_succ] at h1
  have hsum : (∑ b : Fin (s-1), p b*t^(b.val+2)) =
      t*(∑ b : Fin (s-1), p b*t^(b.val+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [show b.val+2=b.val+1+1 by omega,pow_succ]
    ring
  rw [hsum] at h0
  exact ⟨hq,by linear_combination h0-t*h1⟩

theorem reserved_zero (s : ℕ) (hs : 3 ≤ s) (t c : ℂ)
    (p q : Fin (s-1) → ℂ) (h : equation s t c 0 0 p q=0) :
    p=0 ∧ q=0 ∧ c=0 := by
  obtain ⟨hq,_⟩ := coupled_relation s hs t c 0 0 p q h
  have hlow : C c*(X+C t)+∑ b, C (p b)*dd t (b.val+3)=0 := by
    simpa [equation,low,hq] using h
  have hp : p=0 := by
    apply triangular_zero (fun b : Fin (s-1) => b.val+2)
      (fun i j h => Fin.ext (by omega)) p (fun b => dd t (b.val+3))
      (C c*(X+C t))
    · intro b
      simp [dd_coeff]
    · intro b k hk
      simp [dd_coeff,show ¬k<b.val+3 by omega]
    · intro b
      simp [coeff_C_mul,coeff_add,coeff_X,coeff_C,
        show b.val+2≠1 by omega,show b.val+2≠0 by omega]
    · exact hlow
  have H := congrArg (fun P : Polynomial ℂ => P.coeff 1) hlow
  exact ⟨hp,hq,by simpa [hp,coeff_C_mul,coeff_add] using H⟩

#print axioms equation_zero_of_roots
#print axioms coupled_relation
#print axioms reserved_zero

end ResearchVerification.Friedland.OddBorderPolynomial
