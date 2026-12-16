import Early39Detectors
import Early39Incidence
import Early39Palette

namespace RectangularH3.AxisGraph.Many
variable {B : Type} {m d s u h q : ℕ}

theorem rooms (hn : m+s=q+1) (f : Fin h → Fin s ↪ Fin d) (marks : Fin d → Fin u ↪ Fin h)
    (hit : ∀ g t, ∃ j, f (marks g t) j=g)
    (l : Palette m d u ↪ B) :
    ∃ e : Fin h → Fin (q+1) ↪ B,
      (∀ i j t, e i j≠l (.inr (.inr t))) ∧
      (∀ i t, ∃ j, e i j=l (.inl t)) ∧
      ∀ g t, ∃ j, e (marks g t) j=l (.inr (.inl g)) := by
  let X := Fin m ⊕ Fin s
  let τ : Fin (q+1) ≃ X := Fintype.equivOfCardEq (by simpa [X] using hn.symm)
  let key (i : Fin h) : X ↪ Palette m d u :=
    ⟨Sum.elim Sum.inl (fun j => .inr (.inl (f i j))), by
      rintro (j|j) (k|k) H
      · exact congrArg Sum.inl (Sum.inl.inj H)
      · cases H
      · cases H
      · exact congrArg Sum.inr ((f i).injective (Sum.inl.inj (Sum.inr.inj H)))⟩
  let e (i) := (τ.toEmbedding.trans (key i)).trans l
  refine ⟨e,?_,?_,?_⟩
  · intro i j t he
    have hz : key i (τ j)=Sum.inr (.inr t) := l.injective he
    cases hτ : τ j <;> rw [hτ] at hz <;> cases hz
  · intro i t
    refine ⟨τ.symm (.inl t),?_⟩
    change l (key i (τ (τ.symm (.inl t)))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  · intro g t
    obtain ⟨j,hj⟩ := hit g t
    refine ⟨τ.symm (.inr j),?_⟩
    change l (key (marks g t) (τ (τ.symm (.inr j)))) = _
    rw [Equiv.apply_symm_apply]
    change l (.inr (.inl (f (marks g t) j)))=_
    rw [hj]

#print axioms rooms
end RectangularH3.AxisGraph.Many

/-!
Simultaneous generic charts with every actual group and every one-label
replacement. A single ambient x,y and a single row matrix M then work
for all annihilator equations.
-/
namespace RectangularH3.AxisGraph.Many
open Nodal Gale Pivot Split
noncomputable section
variable {B A : Type} [Fintype B] [Fintype A] [DecidableEq A] [DecidableEq B]
variable {m d s u h q : ℕ}

theorem actual (hn : m+s=q+1) (f : Fin h → Fin s ↪ Fin d) (marks : Fin d → Fin u ↪ Fin h)
    (hit : ∀ g t, ∃ j, f (marks g t) j=g)
    (l : Palette m d u ↪ B) (p : B ⊕ A → Fin (d+1))
    (hr : ∀ g : Fin d, p (.inl (l (.inr (.inl g))))=g.succ)
    (hz : ∀ j : Fin u, p (.inl (l (.inr (.inr j))))=0)
    (hc : ∀ t : Fin (q+1) ↪ B, (∀ i, ∃ j, t j=l (.inl i)) →
      Capacity (realMarks t A) p)
    (r : Fin (d+1) → B) :
    ∃ e : Fin h → Fin (q+1) ↪ B, (∀ i j t, e i j≠l (.inr (.inr t))) ∧
      ∃ M : Fin h → Fin u → ℂ, (∀ i j, (∀ g, marks g j≠i) → M i j=0) ∧
      ∃ x : Label p r → Row A → ℂ, ∃ y : Label p r → B → ℂ,
        GaleDirect (tag (fun i j => .inl (e i j)) (fun t => .inl (l (.inr (.inr t)))))
          (wt M) x y := by
  classical
  obtain ⟨e,he,hm,ha⟩ := rooms hn f marks hit l
  let a := marks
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
  obtain ⟨w,hw,hA⟩ := ((Contact.generic_forall
    (fun t : T => generic_simultaneous _ _ v hv hnv (hc t.val t.property))).and
      (Contact.generic_forall (fun t : T =>
        Contact.generic_forall (chart_open _ _ v hv hnv (hc t.val t.property))))).nonempty
  let y (j : Fin u) := l (.inr (.inr j))
  have hz' : ∃ M : Fin h → Fin u → ℂ, (∀ i j, (∀ g, a g j≠i) → M i j=0) ∧
      GaleDirect (tag (fun i j => .inl (e i j)) (fun t => .inl (y t)))
        (wt M) (left p r v w) (right p r) := by
    refine ensemble e y he hz hv (fun i => hw ⟨e i,hm i⟩) a ?_
    intro g t
    obtain ⟨k,hk⟩ := ha g t
    refine ⟨k,by rw [hk,hr],hA ⟨replace (e (a g t)) k (y t) (fun j => he _ j t),?_⟩ _⟩
    intro i
    obtain ⟨j,hj⟩ := hm (a g t) i
    have hne : j≠k := by
      intro h
      subst j
      cases l.injective (hk.symm.trans hj)
    refine ⟨j,?_⟩
    change (if j=k then y t else e (a g t) j)=_
    rw [if_neg hne,hj]
  obtain ⟨M,hsparse,hM⟩ := hz'
  exact ⟨e,he,M,hsparse,left p r v w,right p r,hM⟩

#print axioms actual
end
end RectangularH3.AxisGraph.Many
