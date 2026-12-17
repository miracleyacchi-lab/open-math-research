import ActualOwnerBlock142

namespace RectangularH3.FortyEight.Mixed
open Module MvPolynomial Submodule
noncomputable section
variable {r a b c p n : ℕ}

theorem actualOwnerJoin142 (z : Marks r a b c → ℂ)
    (f : Fin p ↪ Fin r) (U : Fin p → Fin n → PairIndex a b → ℂ)
    (hx : LinearIndependent ℂ (xAt z ∘ f)) (hy : LinearIndependent ℂ (yAt z ∘ f))
    (hind : ∀ i, LinearIndependent ℂ (fun l => (allRadials z).mkQ
      (pairLift (xAt z (f i)) (yAt z (f i)) (splitPair a b (U i l)))))
    (hex : ∀ i, LinearIndependent ℂ (fun q : { q : Fin p // q ≠ i } =>
       (span ℂ (insert (yAt z (f i)) (Set.range (fun l j => U i l (.inr j))))).mkQ
          (yAt z (f q.val)))) :
    LinearIndependent ℂ (fun o : Fin p × Fin n =>
      (OutsideSelectedRadials133 z f).mkQ
        (pairLift (xAt z (f o.1)) (yAt z (f o.1)) (splitPair a b (U o.1 o.2)))) := by
  classical
  let X := xAt z ∘ f
  let Y := yAt z ∘ f
  let B : Fin p → Fin n → PairSpace a b := fun i l =>
    pairLift (X i) (Y i) (splitPair a b (U i l))
  rw [Fintype.linearIndependent_iff]
  intro w hw o
  have hmem : (∑ i, ∑ l, w (i,l) • B i l) ∈ OutsideSelectedRadials133 z f := by
    apply (Quotient.mk_eq_zero _).mp
    change (OutsideSelectedRadials133 z f).mkQ (∑ i, ∑ l, w (i,l) • B i l) = 0
    simp_rw [map_sum,map_smul]
    simpa only [Fintype.sum_prod_type,B,X,Y,Function.comp_apply] using hw
  obtain ⟨q,hq⟩ := (mem_span_range_iff_exists_fun ℂ).mp hmem
  let A (i : Fin p) (k : Fin a) := (∑ l, w (i,l) * U i l (.inl k)) - q i * X i k
  let C (i : Fin p) (j : Fin b) := ∑ l, w (i,l) * U i l (.inr j)
  have eq (i : Fin p) (j : Fin b) (k : Fin a) :
      Y i j * A i k + C i j * X i k =
        (∑ l, w (i,l) • B i l) j k - q i * radial (X i) (Y i) j k := by
    change Y i j * ((∑ l, w (i,l) * U i l (.inl k)) - q i * X i k) +
      (∑ l, w (i,l) * U i l (.inr j)) * X i k =
      (∑ l, w (i,l) • B i l) j k - q i * (Y i j * X i k)
    have bb (l : Fin n) : (w (i,l) • B i l) j k =
        w (i,l) * (Y i j * U i l (.inl k) + U i l (.inr j) * X i k) := rfl
    simp only [Finset.sum_apply,bb,mul_sub,Finset.mul_sum,Finset.sum_mul]
    rw [sub_add_eq_add_sub,← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro l _
      ring
    · ring
  have hz (j : Fin b) (k : Fin a) : ∑ i, (Y i j * A i k + C i j * X i k) = 0 := by
    simp_rw [eq]
    rw [Finset.sum_sub_distrib,sub_eq_zero]
    have hh := congrFun (congrFun hq.symm j) k
    simpa only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,X,Y,Function.comp_apply] using hh
  have hlocal : ∀ i, C i ∈ span ℂ (Set.range Y) → C i ∈ span ℂ {Y i} := by
    intro i hm
    let Q := span ℂ (insert (Y i) (Set.range (fun l j => U i l (.inr j))))
    apply line_from_others142 Y i Q (subset_span (Set.mem_insert _ _)) (hex i) _ _ hm
    have eqC : C i = ∑ l, w (i,l) • (fun j => U i l (.inr j)) := by
      funext j
      simp [C,Finset.sum_apply]
    rw [eqC]
    exact Q.sum_mem (fun l _ => Q.smul_mem _ (subset_span (Or.inr (Set.mem_range_self l))))
  have hb := radial_blocks142 X A Y C hx hy hlocal hz
  have hQ : (allRadials z).mkQ (∑ l, w (o.1,l) • B o.1 l) = 0 := by
    apply (Quotient.mk_eq_zero _).mpr
    have hh : (∑ l, w (o.1,l) • B o.1 l) = q o.1 • radial (X o.1) (Y o.1) := by
      funext j k
      exact sub_eq_zero.mp ((eq o.1 j k).symm.trans (hb o.1 j k))
    rw [hh]
    exact (allRadials z).smul_mem _ (subset_span (Set.mem_range_self (f o.1)))
  rw [map_sum] at hQ
  simp_rw [map_smul] at hQ
  exact Fintype.linearIndependent_iff.mp (hind o.1) _ hQ o.2

#print axioms actualOwnerJoin142
end
end RectangularH3.FortyEight.Mixed
