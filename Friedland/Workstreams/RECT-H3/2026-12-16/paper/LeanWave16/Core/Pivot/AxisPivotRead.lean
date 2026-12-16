import AxisPivotSlots

/-! Rank opens for all choices of one extra marked colour, and the
coordinate test detecting a shared pivot in a sum of normals. -/
namespace RectangularH3.AxisGraph.Pivot
open Nodal MvPolynomial
noncomputable section

section
variable {I Q G : Type} [Fintype I] [Fintype Q] [Fintype G] [DecidableEq G]
variable (s : I ↪ Q) (p : Q → G) (v : Q → ℂ)

theorem generic_simultaneous (hv : Function.Injective v) (hn : ∀ j, v j ≠ 0)
    (hc : Capacity s p) : Contact.Generic (fun w => Simultaneous s p v w) := by
  apply (Contact.generic_forall (chart_open s p v hv hn hc)).mono
  intro w hw g u hsame hsum hrows i
  let f (t : Outside s p g) := u t.val
  have extSum (F : I → ℂ) :
      (∑ t : Outside s p g, F t.val * f t) = ∑ t : I, F t * u t := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro t ht
    have h : p (s t) = g := by
      by_contra h
      exact ht ⟨⟨t,h⟩,rfl⟩
    rw [hsame _ h, mul_zero]
  have hz : ((chart s p v g).map (eval w)).mulVec f = 0 := by
    funext j
    cases j with
    | none =>
      rw [chart_sum]
      simpa using (extSum (fun _ => 1)).trans (by simpa using hsum)
    | some j =>
      rw [chart_mul]
      exact (extSum (fun t => weight p v w j.val (s t))).trans (hrows j.val j.property)
  have hu : f = 0 := hw g (hz.trans (Matrix.mulVec_zero _).symm)
  by_cases hi : p (s i) = g
  · exact hsame i hi
  · exact congrFun hu ⟨i,hi⟩

end
variable {I B A G : Type} [Fintype I] [Fintype B] [Fintype A]
variable [DecidableEq A] [DecidableEq B]
variable {s : I ↪ B} {p : B ⊕ A → G} {v : B ⊕ A → ℂ} {r : G → B} {w : G → ℂ}

theorem read_at (hv : Function.Injective v)
    (H : Simultaneous (realMarks s A) p v w)
    (F : I → B → Row A → ℂ) (hF : ∀ i, Ann (left p r v w) (right p r) (.inl (s i)) (F i))
    (g : G) (h0 : ∑ i, F i (r g) none = 0)
    (h1 : ∀ z, p z = g → ∑ i, F i (read p r z).1 (read p r z).2 = 0) :
    ∀ i, F i (r g) none = 0 := by
  apply H g (fun i => F i (r g) none) _ h0
  · intro z hz
    refine Eq.trans ?_ (h1 z hz)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hz]
    exact (read_eq hv (hF i) z).symm
  · intro i hi
    change p (.inl (s i)) = g at hi
    rw [← hi, ← base_eq (hF i) (s i)]
    exact mark_zero (hF i) _

theorem direct_at (hv : Function.Injective v)
    (H : Simultaneous (realMarks s A) p v w) :
    Direct (labelMarks s p r) (left p r v w) (right p r) := by
  intro F hF hsum t
  apply ann_zero_of_base hv (hF t)
  intro g
  exact read_at hv H F hF g (hsum _ _) (fun _ _ => hsum _ _) t

#print axioms read_at
#print axioms direct_at
end
end RectangularH3.AxisGraph.Pivot
