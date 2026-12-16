import AxisGraphPairs

/-!
# Direct sums of actual pair normals

The proof reads one coordinate per slot in the *same* sum of forms.
For a fixed colour all normals marked with it have zero base coefficient;
the remaining coefficients then vanish by that colour's Cauchy chart.
-/
namespace RectangularH3.AxisGraph
open Nodal
noncomputable section

variable {I B A G : Type} [Fintype I] [Fintype B] [Fintype A] [Fintype G]
variable [DecidableEq B] [DecidableEq A] [DecidableEq G]
variable (s : I ↪ B) (p : B ⊕ A → G) (r : G → B)

def realMarks (A : Type) : I ↪ B ⊕ A :=
  ⟨fun i => Sum.inl (s i), fun _ _ h => s.injective (Sum.inl.inj h)⟩

def labelMarks : I ↪ Label p r :=
  ⟨fun i => Sum.inl (s i), fun _ _ h => s.injective (Sum.inl.inj h)⟩

theorem direct_of_slots (hc : Capacity (realMarks s A) p) :
    ∃ x : Label p r → Row A → ℂ, ∃ y : Label p r → B → ℂ,
      Direct (labelMarks s p r) x y := by
  let e := Fintype.equivFin (B ⊕ A)
  let v (q : B ⊕ A) : ℂ := ((e q).val+1 : ℕ)
  have hv : Function.Injective v := fun _ _ h =>
    e.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective h)))
  have hn (q : B ⊕ A) : v q ≠ 0 := by
    intro h
    exact Nat.succ_ne_zero _ (Nat.cast_injective (show ((e q).val+1 : ℕ) = ((0 : ℕ) : ℂ) from
      h.trans Nat.cast_zero.symm))
  obtain ⟨w, hw⟩ := simultaneous _ _ v hv hn hc
  refine ⟨left p r v w, right p r, ?_⟩
  intro F h hsum t
  apply ann_zero_of_base hv (h t)
  intro g
  apply hw g (fun i => F i (r g) none) _ (hsum (r g) none) _ t
  · intro i hi
    change p (.inl (s i)) = g at hi
    rw [← hi, ← base_eq (i:=s i) (h i) (s i)]
    exact mark_zero (i:=s i) (h i) _
  · intro q hq
    refine Eq.trans ?_ (hsum (read p r q).1 (read p r q).2)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hq]
    exact (read_eq (i:=s i) hv (h i) q).symm

omit [DecidableEq A] [DecidableEq G] in
theorem label_card (hr : ∀ g, p (.inl (r g)) = g) :
    Fintype.card (Label p r) = Fintype.card B + ((Fintype.card B - Fintype.card G)
      + Fintype.card A * (Fintype.card B - 1)) := by
  let key : G ≃ {j : B // j = r (p (.inl j))} :=
    { toFun := fun g => ⟨r g, by rw [hr]⟩
      invFun := fun j => p (.inl j.val)
      left_inv := hr
      right_inv := fun j => Subtype.ext j.property.symm }
  have he : Fintype.card (Edge p r) = Fintype.card B - Fintype.card G :=
    (Fintype.card_subtype_compl (fun j => j = r (p (.inl j)))).trans
      (congrArg (Fintype.card B - ·) (Fintype.card_congr key).symm)
  have hs (k : A) : Fintype.card (Star p r k) = Fintype.card B - 1 := by
    refine (Fintype.card_subtype_compl (fun j => j = r (p (.inr k)))).trans ?_
    simp
  simp [Label,Fintype.card_sigma,he,hs]

#print axioms direct_of_slots
#print axioms label_card
end
end RectangularH3.AxisGraph
