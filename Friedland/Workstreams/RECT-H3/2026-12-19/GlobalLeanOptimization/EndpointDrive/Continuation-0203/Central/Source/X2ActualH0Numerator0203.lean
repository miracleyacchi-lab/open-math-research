import X2ActualFullFreeOrbit0134
import X2LiteralNumerators0134
import X2NonzeroColumnScale0203

namespace RectangularH3.X2
open MvPolynomial RectangularH3.X1
noncomputable section

variable {K σ G I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)]
variable [∀u,DecidableEq (T u)] [DecidableEq J]

abbrev AllAugMarks0203 (i j : G) (s : Finset (rawBasic0134 (B:=B))) :=
  coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j ⊕ (s × J)

def X2RawReceiver0134.evalRecord0203
    (A : X2RawReceiver0134 (MvPolynomial σ K) G I J B Q T W WP WC)
    (x : σ → K) : X2RawReceiver0134 K G I J B Q T W WP WC :=
  ⟨fun u => (A.donor u).evalAt x,fun u l b => eval x (A.w u l b),
   fun u l b => eval x (A.wp u l b),fun u l b => eval x (A.wc u l b),
   fun u => eval x (A.anchor u)⟩

def actualH0MarkNumerator0203
    (A : X2RawReceiver0134 (MvPolynomial σ K) G I J B Q T W WP WC)
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) :
    AllAugMarks0203 (J:=J) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j s →
      (I×J → MvPolynomial σ K) × MvPolynomial σ K
  | .inl (.inl (.basicOrd l)) =>
      (fun r => (A.donor i).y (.inl l) r.1*(A.donor i).z (.inl l) r.2,1)
  | .inl (.inl (.specialOrd l)) =>
      (fun r => (A.donor i).y (.inr (.inr l)) r.1*(A.donor i).z (.inr (.inr l)) r.2,1)
  | .inl (.inl (.basicDiff l w)) =>
      (primaryNumerator0134 (A.donor i) (A.w i w) (.inl l),
       primaryDenominator0134 (A.donor i) (.inl l))
  | .inl (.inl (.specialDiff l w)) =>
      (primaryNumerator0134 (A.donor i) (A.wp i w) (.inr (.inr l)),
       primaryDenominator0134 (A.donor i) (.inr (.inr l)))
  | .inl (.inr (.routineOrd l)) =>
      (fun r => (A.donor j).y (.inr (.inl l)) r.1*(A.donor j).z (.inr (.inl l)) r.2,1)
  | .inl (.inr (.specialOrd l)) =>
      (fun r => (A.donor j).y (.inr (.inr l)) r.1*(A.donor j).z (.inr (.inr l)) r.2,1)
  | .inl (.inr (.routineDiff l w)) =>
      (secondaryNumerator0134 (A.donor j) (A.w j w) (A.anchor j) (.inl l),
       secondaryDenominator0134 (A.donor j) (A.anchor j))
  | .inl (.inr (.specialDiff l w)) =>
      (secondaryNumerator0134 (A.donor j) (A.wc j w) ((A.donor j).slope (.inr (.inr l))) (.inr l),
       secondaryDenominator0134 (A.donor j) ((A.donor j).slope (.inr (.inr l))))
  | .inr d => (fun r => if r.2=d.2 then (A.donor d.1.val.1).y (.inl d.1.val.2) r.1 else 0,1)

variable [Fintype J]

theorem actual_h0_mark_numerator_readback0203
    (A : X2RawReceiver0134 (MvPolynomial σ K) G I J B Q T W WP WC)
    (x : σ → K) (i j : G) (s : Finset (rawBasic0134 (B:=B)))
    (hI : Function.Injective ((A.donor i).evalAt x).slope)
    (hJ : Function.Injective ((A.donor j).evalAt x).slope)
    (hAnchor : ∀ l : B j,((A.donor j).evalAt x).slope (.inl l)≠eval x (A.anchor j))
    (m : AllAugMarks0203 (J:=J) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j s) :
    let d := actualH0MarkNumerator0203 A i j s m
    eval x d.2≠0 ∧ ∀ r,eval x (d.1 r) =
      eval x d.2 * augmentedFreeThird0134 ((A.evalRecord0203 x).core i j) (A.evalRecord0203 x).freeBasicY s r m := by
  classical
  rcases m with (m | ⟨l,d⟩)
  · rcases m with (m|m)
    · cases m with
      | basicOrd l => simp [actualH0MarkNumerator0203,augmentedFreeThird0134,
          X2RawReceiver0134.core,literalCoreColumn0134,primaryColumn0134,ordinary0134, X2RawReceiver0134.evalRecord0203,LiteralDonor0134.evalAt]
      | specialOrd l => simp [actualH0MarkNumerator0203,augmentedFreeThird0134,
          X2RawReceiver0134.core,literalCoreColumn0134,primaryColumn0134,ordinary0134, X2RawReceiver0134.evalRecord0203,LiteralDonor0134.evalAt]
      | basicDiff l w =>
        simp only [actualH0MarkNumerator0203,augmentedFreeThird0134,
          Sum.elim_inl,X2RawReceiver0134.core,literalCoreColumn0134,
          primaryColumn0134,X2RawReceiver0134.evalRecord0203]
        exact primary_numerator_sound0134 (A.donor i) (A.w i w) x (.inl l) hI
      | specialDiff l w =>
        simp only [actualH0MarkNumerator0203,augmentedFreeThird0134,
          Sum.elim_inl,X2RawReceiver0134.core,literalCoreColumn0134,
          primaryColumn0134,X2RawReceiver0134.evalRecord0203]
        exact primary_numerator_sound0134 (A.donor i) (A.wp i w) x (.inr (.inr l)) hI
    · cases m with
      | routineOrd l => simp [actualH0MarkNumerator0203,augmentedFreeThird0134,
          X2RawReceiver0134.core,literalCoreColumn0134,secondaryColumn0134,ordinary0134, X2RawReceiver0134.evalRecord0203,LiteralDonor0134.evalAt]
      | specialOrd l => simp [actualH0MarkNumerator0203,augmentedFreeThird0134,
          X2RawReceiver0134.core,literalCoreColumn0134,secondaryColumn0134,ordinary0134, X2RawReceiver0134.evalRecord0203,LiteralDonor0134.evalAt]
      | routineDiff l w =>
        simp only [actualH0MarkNumerator0203,augmentedFreeThird0134,
          Sum.elim_inl,X2RawReceiver0134.core,literalCoreColumn0134,
          secondaryColumn0134,X2RawReceiver0134.evalRecord0203]
        exact secondary_numerator_sound0134 (A.donor j) (A.w j w) (A.anchor j) x (.inl l) hAnchor
      | specialDiff l w =>
        simp only [actualH0MarkNumerator0203,augmentedFreeThird0134,
          Sum.elim_inl,X2RawReceiver0134.core,literalCoreColumn0134,
          secondaryColumn0134,X2RawReceiver0134.evalRecord0203]
        exact secondary_numerator_sound0134 (A.donor j) (A.wc j w) ((A.donor j).slope (.inr (.inr l))) x (.inr l)
          (fun b => hJ.ne (by simp : (Sum.inl b : B j ⊕ (Q j ⊕ T j))≠.inr (.inr l)))
  · refine ⟨by simp [actualH0MarkNumerator0203],?_⟩
    intro r
    by_cases hr : r.2=d <;> simp [actualH0MarkNumerator0203,hr,augmentedFreeThird0134,
      freeThirdColumn0134, X2RawReceiver0134.freeBasicY, X2RawReceiver0134.evalRecord0203,
      LiteralDonor0134.evalAt, Pi.basisFun_apply, Pi.single_apply]

variable [Fintype I] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]

theorem actual_h0_numerator_rank0203
    (A : X2RawReceiver0134 (MvPolynomial σ K) G I J B Q T W WP WC)
    (x : σ → K) (i j : G) (s : Finset (rawBasic0134 (B:=B)))
    (hI : Function.Injective ((A.donor i).evalAt x).slope)
    (hJ : Function.Injective ((A.donor j).evalAt x).slope)
    (hAnchor : ∀ l : B j,((A.donor j).evalAt x).slope (.inl l)≠eval x (A.anchor j)) :
    ((Matrix.of fun r m => (actualH0MarkNumerator0203 A i j s m).1 r).map (eval x)).rank =
      (augmentedFreeThird0134 ((A.evalRecord0203 x).core i j)
        (A.evalRecord0203 x).freeBasicY s).rank := by
  let d := fun m => eval x (actualH0MarkNumerator0203 A i j s m).2
  apply rank_eq_of_nonzero_column_scale0203 _ _ d
  · intro m
    exact (actual_h0_mark_numerator_readback0203 A x i j s hI hJ hAnchor m).1
  · intro m
    funext r
    exact (actual_h0_mark_numerator_readback0203 A x i j s hI hJ hAnchor m).2 r

#print axioms actual_h0_numerator_rank0203
#print axioms actual_h0_mark_numerator_readback0203
end
end RectangularH3.X2
