import SharedSpineSchubertRawPairPivot

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
/-- All prescribed actual normal frames on the same raw mark, transported by
their fixed pivots and by the common physical quotient-coordinate rows.
The special mark need not satisfy the other contact predicates. -/
theorem simultaneous_actual_normal_schubert_pullback
    {K Z I p u q H G : Type} [Field K] [Infinite K] [Fintype I] [Fintype G]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype u] [Fintype H]
    (Q : MvPolynomial (I × H × q) K)
    (B : I → Matrix p p (MvPolynomial Z K)) (C : I → Matrix p q (MvPolynomial Z K))
    (D : I → Matrix u p (MvPolynomial Z K)) (E : I → Matrix u q (MvPolynomial Z K))
    (P : I → Matrix H (p ⊕ q) K)
    (guard : MvPolynomial Z K) (hguard : guard ≠ 0)
    (contact : G → MvPolynomial Z K) (hc : ∀ g, contact g ≠ 0)
    (good : (Z → K) → Prop) (hg : ∀ x, eval x guard ≠ 0 → good x)
    (hrank : ∀ i x, good x →
      ((Matrix.fromBlocks (B i) (C i) (D i) (E i)).map (eval x)).rank ≤ Fintype.card p)
    (x₀ : Z → K) (hg₀ : good x₀) (hd₀ : ∀ i, ((B i).map (eval x₀)).det ≠ 0)
    (target : I → Matrix (p ⊕ q) q K)
    (htinj : ∀ i, Function.Injective (target i).mulVec)
    (ht : ∀ i, LinearMap.range (target i).mulVecLin =
       LinearMap.ker ((Matrix.fromBlocks (B i) (C i) (D i) (E i)).map (eval x₀)).mulVecLin)
    (hQ₀ : eval (fun t => (P t.1 * target t.1) t.2.1 t.2.2) Q ≠ 0) :
    ∃ (x : Z → K) (A : I → Matrix H q K),
      eval x guard ≠ 0 ∧ (∀ g, eval x (contact g) ≠ 0) ∧
      eval (fun t => A t.1 t.2.1 t.2.2) Q ≠ 0 ∧
      ∀ i, LinearMap.range (A i).mulVecLin =
        (LinearMap.ker ((Matrix.fromBlocks (B i) (C i) (D i) (E i)).map (eval x)).mulVecLin).map
          (P i).mulVecLin := by
  classical
  choose N hRef hRange using fun i => actual_normal_fixed_pivot_polynomial_frame
    (B i) (C i) (D i) (E i) good (hrank i) x₀ hg₀ (hd₀ i) (target i) (htinj i) (ht i)
  let F : I → Matrix H q (MvPolynomial Z K) := fun i => ((P i).map MvPolynomial.C) * N i
  have hF (x : Z → K) (i : I) : (F i).map (eval x) = P i * (N i).map (eval x) := by
    dsimp only [F]
    rw [Matrix.map_mul]
    congr 1
    ext j k
    simp
  let Qraw := aeval (fun t => F t.1 t.2.1 t.2.2) Q
  have hQ (x : Z → K) : eval x Qraw =
      eval (fun t => ((F t.1).map (eval x)) t.2.1 t.2.2) Q := by
    change aeval x (aeval (fun t => F t.1 t.2.1 t.2.2) Q) = _
    rw [comp_aeval_apply]
    rfl
  have hn : Qraw ≠ 0 := by
    intro h
    have hq := hQ x₀
    rw [h, map_zero] at hq
    exact hQ₀ (by simpa only [hF,hRef] using hq.symm)
  have hdet (x : Z → K) (i : I) : eval x (B i).det = ((B i).map (eval x)).det :=
    (eval x).map_det (B i)
  have hD (i : I) : (B i).det ≠ 0 := by
    intro h
    exact hd₀ i (by rw [← hdet, h,map_zero])
  let U := guard * ((∏ g, contact g) * ((∏ i, (B i).det) * Qraw))
  have hu : U ≠ 0 := mul_ne_zero hguard (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun g _ => hc g))
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hD i)) hn))
  obtain ⟨x,hx⟩ : ∃ x : Z → K, eval x U ≠ 0 := by
    by_contra! h
    exact hu (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  have hh : eval x guard ≠ 0 ∧ (∀ g, eval x (contact g) ≠ 0) ∧
      (∀ i, eval x (B i).det ≠ 0) ∧ eval x Qraw ≠ 0 := by
    simpa only [U,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies] using hx
  refine ⟨x,fun i => (F i).map (eval x),hh.1,hh.2.1,hQ x ▸ hh.2.2.2,?_⟩
  intro i
  change LinearMap.range ((F i).map (eval x)).mulVecLin = _
  rw [hF x i,Matrix.mulVecLin_mul,LinearMap.range_comp,
    hRange i x (hg x hh.1) (by rw [← hdet]; exact hh.2.2.1 i)]
#print axioms simultaneous_actual_normal_schubert_pullback
end RectangularH3.SharedSpine
