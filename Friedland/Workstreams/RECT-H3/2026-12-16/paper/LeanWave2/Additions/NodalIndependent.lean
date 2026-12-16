import NodalContact

/-! The w ordinary marks and m exceptional marks have independent
annihilator spaces. This is a direct sum assertion, not just a bound on
the dimension of each individual space. -/

namespace RectangularH3.Nodal
noncomputable section

variable {n m w : ℕ}

def marked (h : w ≤ m) : (Fin w ⊕ Fin m) ↪ Lab n m where
  toFun q := q.elim (fun i => (0,Fin.castLE h i)) (fun j => (1,j))
  inj' := by
    rintro (i|i) (j|j) hq
    · exact congrArg Sum.inl ((Fin.castLEEmb h).injective (congrArg Prod.snd hq))
    · exact False.elim (zero_ne_one_idx (n:=n) (congrArg Prod.fst hq))
    · exact False.elim (zero_ne_one_idx (n:=n) (congrArg Prod.fst hq.symm))
    · exact congrArg Sum.inr (congrArg Prod.snd hq)

/-- The exact direct sum for this ordered list of w+m contacts. -/
theorem independent (h : w ≤ m) (ha : w ≤ n+3) (hm : 3 ≤ m) (F : Fin w ⊕ Fin m → Form n m)
    (hs : ∀ p, Singular (F p) (marked h p))
    (he : ∀ k i, ∑ p, F p k i = 0) : ∀ p, F p = 0 := by
  have hl (i : Fin w) : Singular (F (.inl i)) (0,Fin.castLE h i) := hs _
  have hr (j : Fin m) : Singular (F (.inr j)) (1,j) := hs _
  have hbase (j : Fin m) (i) : F (.inr j) 0 i = 0 := by
    rw [(hr j).base i,second_base hm (hr j),zero_mul]
  have hv : (fun q : Fin w => F (.inl q) 0 0) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun q : Fin w => node (Fin.castLE h q))
      (node_inj.comp (Fin.castLEEmb h).injective)
    intro i
    have hh := he 0 (Fin.castLE ha i)
    rw [Fintype.sum_sum_type] at hh
    simp only [hbase,Finset.sum_const_zero,add_zero] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro q _
    exact ((hl q).base (Fin.castLE ha i)).symm
  have hz (i : Fin w) : F (.inl i) = 0 :=
    first_zero (hl i) (congrFun hv i)
  rintro (i|j)
  · exact hz i
  funext k i
  change F (.inr j) k i = 0
  cases k using Fin.cases with
  | zero => exact hbase j i
  | succ k =>
    by_cases hk : k = finRotate m j
    · have hh := he k.succ i
      rw [Fintype.sum_sum_type] at hh
      simp only [hz,Pi.zero_apply,Finset.sum_const_zero,zero_add] at hh
      rw [Finset.sum_eq_single j] at hh
      · exact hh
      · intro q _ hq
        exact second_zero hm (hr q)
          (fun e => hq ((finRotate m).injective (e.symm.trans hk))) i
      · simp
    · exact second_zero hm (hr j) hk i

end
#print axioms independent
end RectangularH3.Nodal
