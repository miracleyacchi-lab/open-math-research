import ActualOutsideRank133

/-! The canonical outside relation space is the projection of a kernel
of a literal polynomial matrix. All columns use the same actual marks
and the previously chosen equivariant tangent word. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k N : ℕ}

abbrev OutUnknown134 (k N : ℕ) := (Fin k ⊕ Fin k) ⊕ Fin N

def outsideEmbed134 : Fin N ↪ OutUnknown134 k N := Function.Embedding.inr

def polyRadial134 (t : Fin r) (j : Fin b) (i : Fin a) :
    MvPolynomial (Marks r a b c) ℂ :=
  X (.inl (t,.inr j)) * X (.inl (t,.inl i))

def polyLift134 (w : Word133 r a b c) (t : Fin r) (j : Fin b) (i : Fin a) :
    MvPolynomial (Marks r a b c) ℂ :=
  X (.inl (t,.inr j)) * w (t,.inl i) + w (t,.inr (.inl j)) * X (.inl (t,.inl i))

def actualRelationMatrix134 (w : Word133 r a b c) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) :
    Matrix (Fin b × Fin a) (OutUnknown134 k N) (MvPolynomial (Marks r a b c) ℂ) :=
  fun (j,i) v => match v with
    | .inl (.inl l) => -polyRadial134 (s l) j i
    | .inl (.inr l) => -polyLift134 w (s l) j i
    | .inr l => polyRadial134 (out l) j i

theorem relationMatrix_apply134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (f : OutUnknown134 k N → ℂ)
    (j : Fin b) (i : Fin a) :
    ((actualRelationMatrix134 w s out).map (eval z)).mulVec f (j,i) =
      ((∑ l, f (.inr l) • outsideRadial133 z out l) -
        ((∑ l : Fin k, f (.inl (.inl l)) • radial (xAt z (s l)) (yAt z (s l))) +
          (∑ l, f (.inl (.inr l)) • selectedLift133 w z s l))) j i := by
  classical
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,map_apply,actualRelationMatrix134,
    polyRadial134,polyLift134,map_neg,map_mul,map_add,eval_X,neg_mul,Finset.sum_neg_distrib,
    Finset.sum_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [radial,selectedLift133,lift,xAt,yAt,Function.comp_apply,mul_comm]
  ring

theorem outside_relation_decomposition134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (v : Fin N → ℂ) :
    v ∈ outsideRelationSpace133 w z s out ↔
      ∃ d : Fin k → ℂ, ∃ e : Fin k → ℂ,
      (∑ l, v l • outsideRadial133 z out l) =
        (∑ l, d l • radial (xAt z (s l)) (yAt z (s l))) +
          (∑ l, e l • selectedLift133 w z s l) := by
  constructor
  · intro hv
    obtain ⟨e,he⟩ := outside_relation_equation133 w z s out v hv
    obtain ⟨d,hd⟩ := (mem_span_range_iff_exists_fun ℂ).mp he
    exact ⟨d,e,sub_eq_iff_eq_add.mp hd.symm⟩
  · rintro ⟨d,e,he⟩
    apply LinearMap.mem_ker.mpr
    change (OutsideSelectedRadials133 z s ⊔ span ℂ (Set.range (selectedLift133 w z s))).mkQ
      (∑ l, v l • outsideRadial133 z out l) = 0
    apply LinearMap.mem_ker.mp
    rw [ker_mkQ,he]
    exact mem_sup.mpr ⟨_,(mem_span_range_iff_exists_fun ℂ).mpr ⟨d,rfl⟩,
      _,(mem_span_range_iff_exists_fun ℂ).mpr ⟨e,rfl⟩,rfl⟩

theorem outside_relation_polynomial134 (w : Word133 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) :
    outsideRelationSpace133 w z s out =
      (LinearMap.ker ((actualRelationMatrix134 w s out).map (eval z)).mulVecLin).map
        (retain28 (outsideEmbed134 (k := k))) := by
  ext v
  constructor
  · intro hv
    obtain ⟨d,e,he⟩ := (outside_relation_decomposition134 w z s out v).mp hv
    let f : OutUnknown134 k N → ℂ := Sum.elim (Sum.elim d e) v
    refine ⟨f,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext p
    obtain ⟨j,i⟩ := p
    change ((actualRelationMatrix134 w s out).map (eval z)).mulVec f (j,i) = 0
    rw [relationMatrix_apply134]
    change ((∑ l, v l • outsideRadial133 z out l) -
      ((∑ l, d l • radial (xAt z (s l)) (yAt z (s l))) +
        (∑ l, e l • selectedLift133 w z s l))) j i = 0
    rw [he,sub_self]
    rfl
  · rintro ⟨f,hf,rfl⟩
    apply (outside_relation_decomposition134 w z s out _).mpr
    refine ⟨fun l => f (.inl (.inl l)),fun l => f (.inl (.inr l)),?_⟩
    apply sub_eq_zero.mp
    funext j i
    exact (relationMatrix_apply134 w z s out f j i).symm.trans
      (congrFun (LinearMap.mem_ker.mp hf) (j,i))

#print axioms outside_relation_polynomial134
end
end RectangularH3.FortyEight.Mixed
