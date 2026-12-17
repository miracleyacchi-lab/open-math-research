import ActualOutsideJet134
import ActualOutsideCost134

/-! Literal moving correction admitting multiple lifts at one owner. -/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial Module Submodule
open scoped BigOperators
noncomputable section
variable {r a b c k u N ρ : ℕ}

abbrev LiftPoly139 (r a b c : ℕ) := MvPolynomial (Marks r a b c) ℂ
abbrev MixedUnknown139 (k u N : ℕ) := (Fin k ⊕ Fin u) ⊕ Fin N

def actualLift139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c)
    (z : Marks r a b c → ℂ) (l : Fin u) : PairSpace a b :=
  lift (xAt z (lab l)) (fun i => eval z (U l i)) (yAt z (lab l)) (fun j => eval z (V l j))

def polyMixedLift139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c)
    (l : Fin u) (j : Fin b) (i : Fin a) : LiftPoly139 r a b c :=
  X (.inl (lab l,.inr j)) * U l i + V l j * X (.inl (lab l,.inl i))

def actualMixedRelation139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) :
    Matrix (Fin b × Fin a) (MixedUnknown139 k u N) (LiftPoly139 r a b c) :=
  fun (j,i) v => match v with
    | .inl (.inl l) => -polyRadial134 (s l) j i
    | .inl (.inr l) => -polyMixedLift139 lab U V l j i
    | .inr l => polyRadial134 (out l) j i

theorem actualMixedRelation_apply139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c)
    (z : Marks r a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (f : MixedUnknown139 k u N → ℂ) (j : Fin b) (i : Fin a) :
    ((actualMixedRelation139 lab U V s out).map (eval z)).mulVec f (j,i) =
      ((∑ l, f (.inr l) • outsideRadial133 z out l) -
        ((∑ l : Fin k, f (.inl (.inl l)) • radial (xAt z (s l)) (yAt z (s l))) +
          (∑ l, f (.inl (.inr l)) • actualLift139 lab U V z l))) j i := by
  classical
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,map_apply,actualMixedRelation139,
    polyRadial134,polyMixedLift139,map_neg,map_mul,map_add,eval_X,neg_mul,Finset.sum_neg_distrib,
    Finset.sum_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [radial,actualLift139,lift,xAt,yAt,mul_comm]
  ring

def derivativeMixedLift139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c)
    (z : Marks r a b c → ℂ) (d : Marks r a b c) (l : Fin u) : PairSpace a b :=
  lift (xAt z (lab l)) (fun i => eval z (pderiv d (U l i)))
    (yAt z (lab l)) (fun j => eval z (pderiv d (V l j)))

theorem pderiv_mixed_lift_y139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c) (out : Fin N ↪ Fin r)
    (z : Marks r a b c → ℂ) (o : Fin N) (j : Fin b) (l : Fin u) (hl : lab l ≠ out o)
    (v : Fin b) (i : Fin a) :
    eval z (pderiv (outsideVariable134 out o j) (polyMixedLift139 lab U V l v i)) =
      derivativeMixedLift139 lab U V z (outsideVariable134 out o j) l v i := by
  classical
  simp [polyMixedLift139,outsideVariable134,pderiv_X,hl,eq_comm,
    derivativeMixedLift139,lift,xAt]; ring

theorem actualMixedRelation_range_inside139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hW : ∀ l, actualLift139 lab U V z l ∈ actualContactPreimage133 z T)
    (f : MixedUnknown139 k u N → ℂ) :
    (fun j i => ((actualMixedRelation139 lab U V s out).map (eval z)).mulVec f (j,i)) ∈
      actualContactPreimage133 z T := by
  let S := actualContactPreimage133 z T
  have hR (l : Fin r) : radial (xAt z l) (yAt z l) ∈ S :=
    all_radials_le_contact_preimage133 z T (subset_span (Set.mem_range_self l))
  have he : (fun j i => ((actualMixedRelation139 lab U V s out).map (eval z)).mulVec f (j,i)) =
    (∑ l, f (.inr l) • outsideRadial133 z out l) -
      ((∑ l : Fin k, f (.inl (.inl l)) • radial (xAt z (s l)) (yAt z (s l))) +
        (∑ l, f (.inl (.inr l)) • actualLift139 lab U V z l)) := by
    funext j i
    exact actualMixedRelation_apply139 lab U V z s out f j i
  rw [he]
  apply S.sub_mem
  · exact S.sum_mem (fun l _ => S.smul_mem _ (hR (out l)))
  · apply S.add_mem
    · exact S.sum_mem (fun l _ => S.smul_mem _ (hR (s l)))
    · exact S.sum_mem (fun l _ => S.smul_mem _ (hW l))

theorem pderiv_mixed_relation_readout139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c) (z : Marks r a b c → ℂ)
    (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r) (f : MixedUnknown139 k u N → ℂ)
    (o : Fin N) (j : Fin b) (hsep : ∀ l, s l ≠ out o) (hsepL : ∀ l, lab l ≠ out o) :
    (fun v i => (((actualMixedRelation139 lab U V s out).map (pderiv (outsideVariable134 out o j))).map
      (eval z)).mulVec f (v,i)) =
      f (.inr o) • Pi.single (M := fun _ : Fin b => Fin a → ℂ) j (xAt z (out o)) -
        ∑ l, f (.inl (.inr l)) • derivativeMixedLift139 lab U V z (outsideVariable134 out o j) l := by
  classical
  funext v i
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Matrix.map_apply,actualMixedRelation139,
    map_neg,pderiv_radial_y134,pderiv_mixed_lift_y139 lab U V out z o j _ (hsepL _),hsep,
    false_and,if_false,neg_zero,zero_mul,Finset.sum_const_zero,zero_add,neg_mul,
    Finset.sum_neg_distrib,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  have hR : (∑ l : Fin N, (if out l = out o ∧ v = j then xAt z (out l) i else 0) *
      f (.inr l)) = f (.inr o) * (Pi.single (M := fun _ : Fin b => Fin a → ℂ) j (xAt z (out o)) v) i := by
    rw [Finset.sum_eq_single o]
    · by_cases hv : v=j
      · subst v; simp [mul_comm]
      · simp [hv]
    · intro l _ hl
      have hn : out l ≠ out o := fun he => hl (out.injective he)
      simp [hn]
    · simp
  rw [hR]
  -- The two signed selected and outside sums use opposite ordering.
  rw [sub_eq_add_neg,add_comm]
  congr 1
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

theorem actual_mixed_outside_jet139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    (hW : ∀ l, actualLift139 lab U V z l ∈ actualContactPreimage133 z T)
    (hLab : ∀ l, lab l ∈ Set.range s)
    (hm : ∀ x, Gale.rankC ((actualMixedRelation139 lab U V s out).map (eval x)) ≤
      Gale.rankC ((actualMixedRelation139 lab U V s out).map (eval z)))
    (C : Matrix (Fin N) (Fin ρ) ℂ) (A : Matrix (Fin u) (Fin ρ) ℂ)
    (hEq : ∀ e, (∑ i, C i e • outsideRadial133 z out i) -
      (∑ l, A l e • actualLift139 lab U V z l) ∈ OutsideSelectedRadials133 z s)
    (o : Fin N) (j : Fin b) :
    ∃ D : Fin u → PairSpace a b,
      (∀ l, D l ∈ LinearMap.range (pairLift (xAt z (lab l)) (yAt z (lab l)))) ∧
      ∀ e, C o e • (actualContactPreimage133 z T).mkQ (Pi.single (M := fun _ : Fin b => Fin a → ℂ) j (xAt z (out o))) =
        ∑ l, A l e • (actualContactPreimage133 z T).mkQ (D l) := by
  classical
  let d : Marks r a b c := outsideVariable134 out o j
  let D (l : Fin u) := derivativeMixedLift139 lab U V z d l
  refine ⟨D,fun l => ⟨(fun i => eval z (pderiv d (U l i)),
      fun j => eval z (pderiv d (V l j))),rfl⟩,?_⟩
  intro e
  obtain ⟨q,hq⟩ := (mem_span_range_iff_exists_fun ℂ).mp (hEq e)
  have hRel : (∑ i, C i e • outsideRadial133 z out i) =
      (∑ l, q l • radial (xAt z (s l)) (yAt z (s l))) +
        ∑ l, A l e • actualLift139 lab U V z l :=
    sub_eq_iff_eq_add.mp hq.symm
  let f : MixedUnknown139 k u N → ℂ :=
    Sum.elim (Sum.elim q (fun l => A l e)) (fun l => C l e)
  have hf : ((actualMixedRelation139 lab U V s out).map (eval z)).mulVec f = 0 := by
    funext p
    obtain ⟨v,i⟩ := p
    rw [actualMixedRelation_apply139]
    change ((∑ i, C i e • outsideRadial133 z out i) -
      ((∑ l, q l • radial (xAt z (s l)) (yAt z (s l))) +
        ∑ l, A l e • actualLift139 lab U V z l)) v i = 0
    rw [hRel,sub_self]
    rfl
  obtain ⟨v,hv⟩ := jet_range28 (actualMixedRelation139 lab U V s out) z hm d f hf
  have hSub : (fun v i => (((actualMixedRelation139 lab U V s out).map (pderiv d)).map
       (eval z)).mulVec f (v,i)) ∈ actualContactPreimage133 z T := by
    have hF := actualMixedRelation_range_inside139 lab U V z T s out hW v
    have hfun := congrArg (fun g : (Fin b × Fin a) → ℂ => fun v i => g (v,i)) hv
    exact hfun ▸ hF
  have hNe (l : Fin k) : s l ≠ out o := by
    intro he
    have ho : out o ∈ Set.range out := Set.mem_range_self o
    rw [hcover] at ho
    exact ho ⟨l,he⟩
  have hNeL (l : Fin u) : lab l ≠ out o := by
    obtain ⟨i,hi⟩ := hLab l
    rw [← hi]
    exact hNe i
  rw [pderiv_mixed_relation_readout139 lab U V z s out f o j hNe hNeL] at hSub
  have hs := (Quotient.mk_eq_zero _).mpr hSub
  change (actualContactPreimage133 z T).mkQ (C o e • Pi.single (M := fun _ : Fin b => Fin a → ℂ) j (xAt z (out o)) -
      ∑ l, A l e • D l) = 0 at hs
  simpa only [map_sub,map_smul,map_sum,sub_eq_zero] using hs

def mixedTangentImage139 (z : Marks r a b c → ℂ) (T : TensorIndex a b c → ℂ)
    (lab : Fin u → Fin r) (l : Fin u) :
    Submodule ℂ (PairSpace a b ⧸ actualContactPreimage133 z T) :=
  (LinearMap.range (pairLift (xAt z (lab l)) (yAt z (lab l)))).map
    (actualContactPreimage133 z T).mkQ

theorem actual_mixed_moving_cost139 (lab : Fin u → Fin r)
    (U : Fin u → Fin a → LiftPoly139 r a b c)
    (V : Fin u → Fin b → LiftPoly139 r a b c) (z : Marks r a b c → ℂ)
    (T : TensorIndex a b c → ℂ) (s : Fin k ↪ Fin r) (out : Fin N ↪ Fin r)
    (hcover : Set.range out = (Set.range s)ᶜ)
    
    (hW : ∀ l, actualLift139 lab U V z l ∈ actualContactPreimage133 z T)
    (hLab : ∀ l, lab l ∈ Set.range s)
    (hm : ∀ x, Gale.rankC ((actualMixedRelation139 lab U V s out).map (eval x)) ≤
      Gale.rankC ((actualMixedRelation139 lab U V s out).map (eval z)))
    (C : Matrix (Fin N) (Fin ρ) ℂ) (A : Matrix (Fin u) (Fin ρ) ℂ)
    (hEq : ∀ e, (∑ i, C i e • outsideRadial133 z out i) -
      (∑ l, A l e • actualLift139 lab U V z l) ∈ OutsideSelectedRadials133 z s) :
    finrank ℂ (outsideIncidence134 z T out C) ≤ ∑ l, finrank ℂ (mixedTangentImage139 z T lab l) := by
  let UU := mixedTangentImage139 z T lab
  let F : (∀ l, UU l) →ₗ[ℂ] (Fin ρ → PairSpace a b ⧸ actualContactPreimage133 z T) :=
    LinearMap.pi fun e => ∑ l, A l e • ((UU l).subtype.comp (LinearMap.proj l))
  have hRange : outsideIncidence134 z T out C ≤ LinearMap.range F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨o,j⟩,rfl⟩
    obtain ⟨D,hD,hE⟩ := actual_mixed_outside_jet139 lab U V z T s out hcover hW hLab hm C A hEq o j
    let f (l : Fin u) : UU l :=
      ⟨(actualContactPreimage133 z T).mkQ (D l),Submodule.mem_map.mpr ⟨D l,hD l,rfl⟩⟩
    refine ⟨f,?_⟩
    funext e
    simp only [F,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.proj_apply,f]
    exact (hE e).symm
  refine (Submodule.finrank_mono hRange).trans ((LinearMap.finrank_range_le F).trans ?_)
  rw [Module.finrank_pi_fintype]

#print axioms actual_mixed_outside_jet139
#print axioms actual_mixed_moving_cost139
end
end RectangularH3.FortyEight.Mixed
