import AxisSplitFan

/-! Construction of overlapping groups for d=h*s:
q+1−s common marks and s private colours per row.
The private colours partition all d nonpivot directions. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale Pivot
noncomputable section
variable {B A : Type} {m q d s h : ℕ}

theorem groups (hn : m+s=q+1) (hd : d=h*s)
    (l : Keys m d ↪ B) :
    ∃ e : Fin h → Fin (q+1) ↪ B,
      (∀ i j, e i j≠l (.inr 0)) ∧
      (∀ i t, ∃ j, e i j=l (.inl t)) ∧
      (∀ g, l (.inr g)≠l (.inr 0) → ∃ i k, e i k=l (.inr g)) := by
  let X := Fin m ⊕ Fin s
  let τ : Fin (q+1) ≃ X := Fintype.equivOfCardEq (by simpa [X] using hn.symm)
  let σ : Fin h × Fin s ≃ Fin d := Fintype.equivOfCardEq (by simpa using hd.symm)
  let key (i : Fin h) : X ↪ Keys m d :=
    ⟨Sum.elim Sum.inl (fun j => .inr (σ (i,j)).succ), by
      rintro (j|j) (k|k) H
      · exact congrArg Sum.inl (Sum.inl.inj H)
      · cases H
      · cases H
      · exact congrArg Sum.inr (congrArg Prod.snd
          (σ.injective (Fin.succ_injective _ (Sum.inr.inj H))))⟩
  let e (i) := (τ.toEmbedding.trans (key i)).trans l
  refine ⟨e,?_,?_,?_⟩
  · intro i j he
    have hz : key i (τ j)=Sum.inr 0 := l.injective he
    cases hτ : τ j <;> rw [hτ] at hz
    case inl t => cases hz
    case inr t => exact Fin.succ_ne_zero _ (Sum.inr.inj hz)
  · intro i t
    refine ⟨τ.symm (.inl t),?_⟩
    change l (key i (τ (τ.symm (.inl t)))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · intro g hg
    cases g using Fin.cases with
    | zero => exact False.elim (hg rfl)
    | succ u =>
      obtain ⟨⟨i,t⟩,hit⟩ := σ.surjective u
      refine ⟨i,τ.symm (.inr t),?_⟩
      change l (key i (τ (τ.symm (.inr t)))) = _
      rw [Equiv.apply_symm_apply,← hit]
      rfl

variable [Fintype B] [Fintype A] [DecidableEq A] [DecidableEq B]
theorem covered (hn : m+s=q+1) (hd : d=h*s)
    (l : Keys m d ↪ B) (p : B ⊕ A → Fin (d+1))
    (hc : ∀ t : Fin (q+1) ↪ B, (∀ i, ∃ j, t j=l (.inl i)) →
      Capacity (realMarks t A) p) :
    let r := fun g => l (.inr g)
    ∃ e : Fin h → Fin (q+1) ↪ B, (∀ i j, e i j≠r 0) ∧
      ∃ x : Label p r → Row A → ℂ, ∃ y : Label p r → B → ℂ,
        GaleDirect (tag (fun i j => .inl (e i j)) (fun _ : Fin 1 => .inl (r 0)))
          (wt (fun _ _ => 1)) x y := by
  classical
  intro r
  obtain ⟨e,hu,he,hr⟩ := groups hn hd l
  let T := {t : Fin (q+1) ↪ B // ∀ i, ∃ j, t j=l (.inl i)}
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let σ := Fintype.equivFin (B ⊕ A)
  let v (t : B ⊕ A) : ℂ := ((σ t).val+1 : ℕ)
  have hv : Function.Injective v := fun _ _ h =>
    σ.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective h)))
  have hnv (j : B ⊕ A) : v j ≠ 0 := by
    intro h
    exact Nat.succ_ne_zero _ (Nat.cast_injective (show ((σ j).val+1 : ℕ) = ((0 : ℕ) : ℂ) from
      h.trans Nat.cast_zero.symm))
  obtain ⟨w,hw⟩ := (Contact.generic_forall
    (fun t : T => generic_simultaneous _ _ v hv hnv (hc t.val t.property))).nonempty
  refine ⟨e,hu,left p r v w,right p r,fan e (r 0) hu hv ?_ ?_⟩
  · exact fun i => hw ⟨e i,he i⟩
  · intro g hg
    obtain ⟨i,k,hk⟩ := hr g hg
    refine ⟨i,k,hk,hw ⟨replace (e i) k (r 0) (hu i),?_⟩⟩
    intro t
    obtain ⟨j,hj⟩ := he i t
    have hne : j≠k := by
      intro h
      subst j
      cases l.injective (hk.symm.trans hj)
    refine ⟨j,?_⟩
    change (if j=k then r 0 else e i j)=_
    rw [if_neg hne,hj]

#print axioms covered
end
end RectangularH3.AxisGraph.Split
