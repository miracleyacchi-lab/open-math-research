import ActualMixedTrueSections141

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
open scoped BigOperators Matrix
noncomputable section
variable {r a b c k m : ℕ}

theorem polynomial_packet_rank_open141 (W : MixedLiftWord139 r a b c m)
    (s : Fin k ↪ Fin r) (z : Marks r a b c → ℂ)
    (hR : LinearIndependent ℂ (fun i => radial (xAt z (s i)) (yAt z (s i))))
    (hW : LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z s).mkQ
      (mixedLiftValue139 W z o))) :
    Contact.Generic (fun x => LinearIndependent ℂ (fun o =>
      (OutsideSelectedRadials133 x s).mkQ (mixedLiftValue139 W x o))) := by
  let M : Matrix (Fin b × Fin a) (Fin m ⊕ Fin k) (MvPolynomial (Marks r a b c) ℂ) :=
    fun (j,i) q => Sum.elim (fun o => W o j i) (fun l => -polyRadial134 (s l) j i) q
  let A (x : Marks r a b c → ℂ) := (M.map (eval x)).mulVecLin
  have eq (x : Marks r a b c → ℂ) (v : Fin m ⊕ Fin k → ℂ) :
      v ∈ LinearMap.ker (A x) ↔
        ∑ o, v (.inl o) • mixedLiftValue139 W x o =
          ∑ l, v (.inr l) • radial (xAt x (s l)) (yAt x (s l)) := by
    have eq' (j : Fin b) (i : Fin a) :
        (A x v) (j,i) = ((∑ o, v (.inl o) • mixedLiftValue139 W x o) -
          (∑ l, v (.inr l) • radial (xAt x (s l)) (yAt x (s l)))) j i := by
      change ((M.map (eval x)).mulVec v) (j,i) = _
      simp only [M,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.map,Matrix.of_apply,Sum.elim_inl,
        Sum.elim_inr,polyRadial134,map_neg,map_mul,eval_X,neg_mul,Finset.sum_neg_distrib,
        Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mixedLiftValue139,radial,xAt,yAt]
      simp only [sub_eq_add_neg]
      apply congrArg₂ (fun a b : ℂ => a + -b)
      · apply Finset.sum_congr rfl
        intro l _
        exact mul_comm _ _
      · apply Finset.sum_congr rfl
        intro l _
        ring
    constructor
    · intro hv
      apply sub_eq_zero.mp
      funext j i
      exact (eq' j i).symm.trans (congrFun (LinearMap.mem_ker.mp hv) (j,i))
    · intro hv
      apply LinearMap.mem_ker.mpr
      funext q
      rcases q with ⟨j,i⟩
      exact (eq' j i).trans (congrFun (congrFun (sub_eq_zero.mpr hv) j) i)
  have hz : LinearMap.ker (A z) = ⊥ := by
    rw [Fintype.linearIndependent_iff] at hW hR
    apply bot_unique
    intro v hv
    have hv' := (eq z v).mp hv
    have hy (o : Fin m) : v (.inl o) = 0 := by
      apply hW (fun i => v (.inl i)) _ o
      have he : (∑ i, v (.inl i) • mixedLiftValue139 W z i) ∈ OutsideSelectedRadials133 z s := by
        rw [hv']
        exact (OutsideSelectedRadials133 z s).sum_mem (fun l _ =>
          (OutsideSelectedRadials133 z s).smul_mem _ (subset_span (Set.mem_range_self l)))
      have hj := (Submodule.Quotient.mk_eq_zero (OutsideSelectedRadials133 z s)).mpr he
      change (OutsideSelectedRadials133 z s).mkQ (∑ i, v (.inl i) • mixedLiftValue139 W z i) = 0 at hj
      simpa only [map_sum,map_smul] using hj
    have hr (l : Fin k) : v (.inr l) = 0 := by
      apply hR (fun i => v (.inr i)) _ l
      rw [← hv']
      simp [hy]
    change v = 0
    funext i
    rcases i with o|l
    · exact hy o
    · exact hr l
  apply (Gale.generic_rank_ge M z).mono
  intro x hx
  have hAz := (A z).finrank_range_add_finrank_ker
  rw [hz,finrank_bot,add_zero] at hAz
  have hAx := (A x).finrank_range_add_finrank_ker
  change finrank ℂ (LinearMap.range (A z)) ≤ finrank ℂ (LinearMap.range (A x)) at hx
  have hk : LinearMap.ker (A x) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [Fintype.linearIndependent_iff]
  intro u hu o
  have hmem : (∑ l, u l • mixedLiftValue139 W x l) ∈ OutsideSelectedRadials133 x s := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (OutsideSelectedRadials133 x s).mkQ (∑ l, u l • mixedLiftValue139 W x l) = 0
    simpa only [map_sum,map_smul] using hu
  obtain ⟨q,hq⟩ := (mem_span_range_iff_exists_fun ℂ).mp hmem
  let v : Fin m ⊕ Fin k → ℂ := Sum.elim u q
  have hv : v ∈ LinearMap.ker (A x) := (eq x v).mpr hq.symm
  rw [hk] at hv
  exact congrFun (show v = 0 from hv) (.inl o)

#print axioms polynomial_packet_rank_open141
end
end RectangularH3.FortyEight.Mixed
