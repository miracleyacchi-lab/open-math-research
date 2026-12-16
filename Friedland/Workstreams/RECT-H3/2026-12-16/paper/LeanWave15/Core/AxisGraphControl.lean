import CauchyPlus
import ContactColumns

/-!
# Simultaneous augmented Cauchy charts for true and auxiliary slots

The parameter is a *single* scalar per colour. For each target colour
we may test a non-empty open by setting only that colour to one. No
independence of different target matrices is assumed.
-/
namespace RectangularH3.AxisGraph
open MvPolynomial
noncomputable section

variable {I Q G : Type} [Fintype I] [Fintype Q] [Fintype G] [DecidableEq G]
variable (s : I ↪ Q) (p : Q → G) (v : Q → ℂ)

abbrev Outside (g : G) := {i : I // p (s i) ≠ g}
abbrev Slots (g : G) := {j : Q // p j = g}

def Capacity : Prop :=
  ∀ g, Fintype.card (Outside s p g) ≤ Fintype.card (Slots p g)+1

def weight (w : G → ℂ) (j i : Q) : ℂ :=
  (w (p j)-w (p i))/(v i-v j)

def chart (g : G) : Matrix (Option (Slots p g)) (Outside s p g) (MvPolynomial G ℂ) :=
  fun j i => j.elim 1 (fun q =>
    (X (p q.val)-X (p (s i.val))) * C (v (s i.val)-v q.val)⁻¹)

omit [Fintype Q] [Fintype G] in
theorem chart_mul (g : G) (w : G → ℂ) (u : Outside s p g → ℂ) (j : Slots p g) :
    ((chart s p v g).map (eval w)).mulVec u (some j) =
      ∑ i, weight p v w j.val (s i.val) * u i := by
  simp [Matrix.mulVec, dotProduct, chart, weight, div_eq_mul_inv]

omit [Fintype Q] [Fintype G] in
theorem chart_sum (g : G) (w : G → ℂ) (u : Outside s p g → ℂ) :
    ((chart s p v g).map (eval w)).mulVec u none = ∑ i, u i := by
  simp [Matrix.mulVec, dotProduct, chart]

omit [Fintype G] in
theorem chart_open (hv : Function.Injective v) (hn : ∀ j, v j ≠ 0)
    (hc : Capacity s p) (g : G) :
    Contact.Generic (fun w : G → ℂ =>
      Function.Injective ((chart s p v g).map (eval w)).mulVec) := by
  let w (x : G) : ℂ := if x=g then 1 else 0
  apply Contact.generic_injective
  refine ⟨w, ?_⟩
  intro x y h
  have h0 : ((chart s p v g).map (eval w)).mulVec (x-y) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hsum : ∑ i, (x-y) i = 0 :=
    (chart_sum s p v g w _).symm.trans (congrFun h0 none)
  let U (i : Outside s p g) := v (s i.val)
  let V (j : Slots p g) := v j.val
  have hd (i : Outside s p g) (j : Slots p g) : U i ≠ V j :=
    fun h => i.property ((congrArg p (hv h)).trans j.property)
  have hz (j : Slots p g) : ∑ i, (x-y) i / (U i-V j) = 0 := by
    refine Eq.trans ?_ ((chart_mul s p v g w (x-y) j).symm.trans (congrFun h0 (some j)))
    apply Finset.sum_congr rfl
    intro i _
    simp [weight, w, i.property, j.property, U, V, div_eq_mul_inv, mul_comm]
  have hh := Packing.cauchyPlus_kernel U V
    (hv.comp (s.injective.comp Subtype.val_injective)) (hv.comp Subtype.val_injective)
    (fun _ => hn _) (fun _ => hn _) hd (hc g) (x-y) hsum hz
  exact sub_eq_zero.mp (funext hh)

def Simultaneous (w : G → ℂ) : Prop :=
  ∀ g (u : I → ℂ), (∀ i, p (s i) = g → u i = 0) →
    (∑ i, u i) = 0 →
    (∀ j, p j = g → ∑ i, weight p v w j (s i) * u i = 0) →
    ∀ i, u i = 0

theorem simultaneous (hv : Function.Injective v) (hn : ∀ j, v j ≠ 0)
    (hc : Capacity s p) : ∃ w, Simultaneous s p v w := by
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨w, hw⟩ := (Contact.generic_forall (chart_open s p v hv hn hc)).nonempty
  refine ⟨w, ?_⟩
  intro g u hsame hsum hrows i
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

#print axioms simultaneous
end
end RectangularH3.AxisGraph
