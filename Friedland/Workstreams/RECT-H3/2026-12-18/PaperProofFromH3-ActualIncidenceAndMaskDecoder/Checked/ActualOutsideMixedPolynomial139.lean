import ActualOutsideMixedRank139
import ActualOutsideSpark134

/-! Polynomial outside relations for independently indexed mixed lifted directions. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k u N : ℕ}

abbrev MixedLiftWord139 (r a b c u : ℕ) :=
  Fin u → Fin b → Fin a → MvPolynomial (Marks r a b c) ℂ

abbrev mixedLiftValue139 (W : MixedLiftWord139 r a b c u) (z : Marks r a b c → ℂ)
    (i : Fin u) : PairSpace a b := fun j k => eval z (W i j k)

abbrev OutMixedUnknown139 (k u N : ℕ) := (Fin k ⊕ Fin u) ⊕ Fin N

def outsideMixedEmbed139 : Fin N ↪ OutMixedUnknown139 k u N := Function.Embedding.inr

def actualMixedRelationMatrix139 (W : MixedLiftWord139 r a b c u) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) :
    Matrix (Fin b × Fin a) (OutMixedUnknown139 k u N) (MvPolynomial (Marks r a b c) ℂ) :=
  fun (j,i) v => match v with
    | .inl (.inl l) => -polyRadial134 (s l) j i
    | .inl (.inr l) => -W l j i
    | .inr l => polyRadial134 (out l) j i

theorem mixedRelationMatrix_apply139 (W : MixedLiftWord139 r a b c u) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (f : OutMixedUnknown139 k u N → ℂ)
    (j : Fin b) (i : Fin a) :
    ((actualMixedRelationMatrix139 W s out).map (eval z)).mulVec f (j,i) =
      ((∑ l, f (.inr l) • outsideRadial133 z out l) -
        ((∑ l : Fin k, f (.inl (.inl l)) • radial (xAt z (s l)) (yAt z (s l))) +
          (∑ l, f (.inl (.inr l)) • mixedLiftValue139 W z l))) j i := by
  classical
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,map_apply,actualMixedRelationMatrix139,
    polyRadial134,map_neg,map_mul,eval_X,neg_mul,Finset.sum_neg_distrib,
    Finset.sum_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [radial,mixedLiftValue139,xAt,yAt,mul_comm]
  ring

theorem outside_mixed_relation_decomposition139 (W : MixedLiftWord139 r a b c u) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (v : Fin N → ℂ) :
    v ∈ outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out ↔
      ∃ d : Fin k → ℂ, ∃ e : Fin u → ℂ,
      (∑ l, v l • outsideRadial133 z out l) =
        (∑ l, d l • radial (xAt z (s l)) (yAt z (s l))) +
          (∑ l, e l • mixedLiftValue139 W z l) := by
  constructor
  · intro hv
    obtain ⟨e,he⟩ := outside_mixed_relation_equation139 (mixedLiftValue139 W z) z s out v hv
    obtain ⟨d,hd⟩ := (mem_span_range_iff_exists_fun ℂ).mp he
    exact ⟨d,e,sub_eq_iff_eq_add.mp hd.symm⟩
  · rintro ⟨d,e,he⟩
    apply LinearMap.mem_ker.mpr
    change (OutsideSelectedRadials133 z s ⊔ span ℂ (Set.range (mixedLiftValue139 W z))).mkQ
      (∑ l, v l • outsideRadial133 z out l) = 0
    apply LinearMap.mem_ker.mp
    rw [ker_mkQ,he]
    exact mem_sup.mpr ⟨_,(mem_span_range_iff_exists_fun ℂ).mpr ⟨d,rfl⟩,
      _,(mem_span_range_iff_exists_fun ℂ).mpr ⟨e,rfl⟩,rfl⟩

theorem outside_mixed_relation_polynomial139 (W : MixedLiftWord139 r a b c u) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) :
    outsideMixedRelationSpace139 (mixedLiftValue139 W z) z s out =
      (LinearMap.ker ((actualMixedRelationMatrix139 W s out).map (eval z)).mulVecLin).map
        (retain28 (outsideMixedEmbed139 (k := k) (u := u))) := by
  ext v
  constructor
  · intro hv
    obtain ⟨d,e,he⟩ := (outside_mixed_relation_decomposition139 W z s out v).mp hv
    let f : OutMixedUnknown139 k u N → ℂ := Sum.elim (Sum.elim d e) v
    refine ⟨f,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext p
    obtain ⟨j,i⟩ := p
    change ((actualMixedRelationMatrix139 W s out).map (eval z)).mulVec f (j,i) = 0
    rw [mixedRelationMatrix_apply139]
    change ((∑ l, v l • outsideRadial133 z out l) -
      ((∑ l, d l • radial (xAt z (s l)) (yAt z (s l))) +
        (∑ l, e l • mixedLiftValue139 W z l))) j i = 0
    rw [he,sub_self]
    rfl
  · rintro ⟨f,hf,rfl⟩
    apply (outside_mixed_relation_decomposition139 W z s out _).mpr
    refine ⟨fun l => f (.inl (.inl l)),fun l => f (.inl (.inr l)),?_⟩
    apply sub_eq_zero.mp
    funext j i
    exact (mixedRelationMatrix_apply139 W z s out f j i).symm.trans
      (congrFun (LinearMap.mem_ker.mp hf) (j,i))

#print axioms outside_mixed_relation_polynomial139
end
end RectangularH3.FortyEight.Mixed
