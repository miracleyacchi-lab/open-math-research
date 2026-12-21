import X2ActualShortWitness0203
import X2H0Card0134

/-! Keep each original basic and ordinary label. At the single optional
third mark, keep exactly the labels of the prescribed W′ basis. -/
namespace RectangularH3.X2
open TensorProduct LinearMap

variable {B T W WP : Type*}

private def retainedPrimaryPosition0245 (e : WP ↪ W) :
    PrimaryMark0134 B T W WP → (B ⊕ T) × Option W
  | .basicOrd b => (.inl b, none)
  | .specialOrd t => (.inr t, none)
  | .basicDiff b w => (.inl b, some w)
  | .specialDiff t u => (.inr t, some (e u))

private theorem retained_primary_inj_0245 (e : WP ↪ W) :
    Function.Injective (retainedPrimaryPosition0245 (B:=B) (T:=T) e) := by
  intro i j h
  cases i <;> cases j <;> simp_all [retainedPrimaryPosition0245]

def retainedPrimaryMark0245 (e : WP ↪ W) :
    PrimaryMark0134 B T W WP ↪ Sigma (fun _ : B ⊕ T => Option W) where
  toFun x := ⟨(retainedPrimaryPosition0245 e x).1,(retainedPrimaryPosition0245 e x).2⟩
  inj' := by
    intro x y h
    apply retained_primary_inj_0245 e
    exact congrArg (fun z : Sigma (fun _ : B ⊕ T => Option W) => (z.1,z.2)) h

variable {k Q I J Z : Type*} [Field k] [Fintype B] [Fintype Q] [Fintype T]
  [Fintype W] [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup Z] [Module k Z]

def primaryEval0245 : B ⊕ T → B ⊕ (Q ⊕ T) :=
  Sum.elim Sum.inl (fun t => .inr (.inr t))

def fullPrimary0245 (D : LiteralDonor0134 k B (Q ⊕ T) I J) (w : W → B → k) :
    Sigma (fun _ : B ⊕ T => Option W) → I × J → k
  | ⟨h,none⟩ => ordinary0134 D (primaryEval0245 h)
  | ⟨h,some d⟩ => primaryDifference0134 D (primaryEval0245 h) (w d)

omit [Fintype Q] [Fintype T] [Fintype W] [Fintype I] [Fintype J] [DecidableEq J] in
theorem primary_column_restrict_0245 (D : LiteralDonor0134 k B (Q ⊕ T) I J)
    (w : W → B → k) (e : WP ↪ W) :
    fullPrimary0245 D w ∘ retainedPrimaryMark0245 e =
      primaryColumn0134 D w (w ∘ e) := by
  funext u
  cases u <;> rfl

/-- Actual lead of (78), with W′ in the same bank and all ordinary
labels unchanged. It is independence in the literal physical quotient. -/
theorem literal_short_retained_projected_rank_0245
    (sl : B ⊕ (Q ⊕ T) → k) (z : B ⊕ (Q ⊕ T) → J → k)
    (third : (J → k) →ₗ[k] Z) (w : W → B → k) (e : WP ↪ W)
    (hsl : Function.Injective sl)
    (hw : LinearIndependent k w) (hm : ∀ d, ∑ l, w d l = 0)
    (hz : LinearIndependent k (third ∘ z ∘ primaryEval0245 (B:=B) (Q:=Q) (T:=T)))
    (hK : 1 + Fintype.card W ≤ Module.finrank k (I → k)) :
    ∃ D : LiteralDonor0134 k B (Q ⊕ T) I J,
      D.slope = sl ∧ D.speed = sl ∧ D.z = z ∧
      LinearIndependent k (TensorProduct.map
        (LinearMap.id : (I → k) →ₗ[k] (I → k)) third ∘
        actualReceiverEquiv0134.symm ∘ primaryColumn0134 D w (w ∘ e)) := by
  obtain ⟨D,hs,hv,hzD,h⟩ := literal_short_leading_projected_rank_0203
    sl primaryEval0245 z third w hsl hw hm hz hK
  refine ⟨D,hs,hv,hzD,?_⟩
  have hlit : LinearIndependent k (TensorProduct.map
      (LinearMap.id : (I → k) →ₗ[k] (I → k)) third ∘
      actualReceiverEquiv0134.symm ∘ fullPrimary0245 D w) := by
    have he : fullPrimary0245 D w =
        (fun a : Sigma (fun _ : B ⊕ T => Option W) =>
        match a.2 with
        | none => ordinary0134 D (primaryEval0245 a.1)
        | some d => primaryDifference0134 D (primaryEval0245 a.1) (w d)) := by
      funext a
      obtain ⟨i,j⟩ := a
      cases j <;> rfl
    rw [he]
    exact h
  have hsub := hlit.comp (retainedPrimaryMark0245 (B:=B) (T:=T) e)
    (retainedPrimaryMark0245 (B:=B) (T:=T) e).injective
  rw [Function.comp_assoc, Function.comp_assoc, primary_column_restrict_0245] at hsub
  exact hsub

end RectangularH3.X2
#print axioms RectangularH3.X2.primary_column_restrict_0245
#print axioms RectangularH3.X2.literal_short_retained_projected_rank_0245
