import X2LongAffineCommon1520
import X2ShortRetained0245

namespace RectangularH3.X2
open LinearMap TensorProduct

/-- Read the aligned (or later nonaligned) full literal bank on the
original marked labels after deleting the actual third directions.
Routine marks remain genuine labels; they are not counted as lead
columns. The special mark retains exactly the prescribed W′ columns. -/
theorem x2_long_primary_physical_lift1520
    {B Q E T R I J Z : Type} [Fintype B] [Fintype Q] [Fintype E]
    [Fintype T] [Fintype I] [Fintype J] [Fintype Z] [DecidableEq J] [DecidableEq Z]
    (A : LiteralDonor0134 ℂ B E I Z) (W : T→B→ℂ) (sub : R↪T)
    (cut : (J→ℂ)→ₗ[ℂ](Z→ℂ)) (hCut : Function.Surjective cut)
    (sq vq : Q→ℂ) (yq : Q→I→ℂ) (zq : Q→J→ℂ)
    (hRank : LinearIndependent ℂ (longLiteralFamily1520 A W)) :
    ∃ D : LiteralDonor0134 ℂ B (Q⊕E) I J,
      D.slope ∘ primaryEval0245=A.slope ∧ D.speed ∘ primaryEval0245=A.speed ∧
      D.y ∘ primaryEval0245=A.y ∧ cut ∘ D.z ∘ primaryEval0245=A.z ∧
      (∀ q,D.slope (.inr (.inl q))=sq q ∧ D.speed (.inr (.inl q))=vq q ∧
        D.y (.inr (.inl q))=yq q ∧ D.z (.inr (.inl q))=zq q) ∧
      LinearIndependent ℂ (TensorProduct.map
        (LinearMap.id : (I→ℂ)→ₗ[ℂ](I→ℂ)) cut ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D W (W ∘ sub)) := by
  classical
  obtain ⟨lift,hlift⟩ := cut.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hCut)
  have hz (x : Z→ℂ) : cut (lift x)=x := LinearMap.congr_fun hlift x
  let extend {V : Type} (f : B⊕E→V) (q : Q→V) : B⊕(Q⊕E)→V :=
    Sum.elim (f ∘ Sum.inl) (Sum.elim q (f ∘ Sum.inr))
  let D : LiteralDonor0134 ℂ B (Q⊕E) I J :=
    ⟨extend A.slope sq,extend A.speed vq,extend A.y yq,extend (lift ∘ A.z) zq⟩
  have hSl : D.slope ∘ primaryEval0245=A.slope := by
    funext h
    cases h <;> rfl
  have hSp : D.speed ∘ primaryEval0245=A.speed := by
    funext h
    cases h <;> rfl
  have hY : D.y ∘ primaryEval0245=A.y := by
    funext h
    cases h <;> rfl
  have hZ : cut ∘ D.z ∘ primaryEval0245=A.z := by
    funext h
    cases h <;> exact hz _
  let pick : PrimaryMark0134 B E T R → (B⊕E)⊕(T×(B⊕E)) :=
    fun a=> match a with
    | .basicOrd b=>.inl (.inl b)
    | .specialOrd e=>.inl (.inr e)
    | .basicDiff b t=>.inr (t,.inl b)
    | .specialDiff e r=>.inr (sub r,.inr e)
  have hp : Function.Injective pick := by
    intro a b h
    cases a <;> cases b <;> simp_all [pick,sub.injective.eq_iff]
  let loc : PrimaryMark0134 B E T R → B⊕E := fun a=> match a with
    | .basicOrd b => .inl b
    | .specialOrd e => .inr e
    | .basicDiff b _ => .inl b
    | .specialDiff e _ => .inr e
  let diff (h : B⊕E) (w : B→ℂ) : I→ℂ := fun i=>
    ∑ b,w b*((A.speed (.inl b)-A.speed h)/(A.slope (.inl b)-A.slope h))*A.y (.inl b) i
  let second : PrimaryMark0134 B E T R → I→ℂ := fun a=>match a with
    | .basicOrd b => A.y (.inl b)
    | .specialOrd e => A.y (.inr e)
    | .basicDiff b t => diff (.inl b) (W t)
    | .specialDiff e r => diff (.inr e) (W (sub r))
  have hFactor (a : PrimaryMark0134 B E T R) :
      actualReceiverEquiv0134.symm (primaryColumn0134 D W (W ∘ sub) a)=
        second a ⊗ₜ[ℂ] lift (A.z (loc a)) := by
    apply actualReceiverEquiv0134.injective
    rw [LinearEquiv.apply_symm_apply]
    funext ij
    rw [actual_receiver_tmul_0134]
    cases a <;> rfl
  have hRead :
      actualReceiverEquiv0134 (k:=ℂ) (I:=I) (J:=Z) ∘
        (TensorProduct.map (LinearMap.id : (I→ℂ)→ₗ[ℂ](I→ℂ)) cut ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D W (W ∘ sub)) =
      longLiteralFamily1520 A W ∘ pick := by
    funext a ij
    change actualReceiverEquiv0134
      (TensorProduct.map (LinearMap.id : (I→ℂ)→ₗ[ℂ](I→ℂ)) cut
        (actualReceiverEquiv0134.symm (primaryColumn0134 D W (W ∘ sub) a))) ij=_
    rw [hFactor,TensorProduct.map_tmul,LinearMap.id_apply,hz,actual_receiver_tmul_0134]
    cases a <;> rfl
  refine ⟨D,hSl,hSp,hY,hZ,(fun _=>⟨rfl,rfl,rfl,rfl⟩),?_⟩
  apply LinearIndependent.of_comp (actualReceiverEquiv0134 (k:=ℂ) (I:=I) (J:=Z)).toLinearMap
  change LinearIndependent ℂ
    (actualReceiverEquiv0134 (k:=ℂ) (I:=I) (J:=Z) ∘
        (TensorProduct.map (LinearMap.id : (I→ℂ)→ₗ[ℂ](I→ℂ)) cut ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D W (W ∘ sub)))
  rw [hRead]
  exact hRank.comp pick hp

#print axioms x2_long_primary_physical_lift1520
end RectangularH3.X2
