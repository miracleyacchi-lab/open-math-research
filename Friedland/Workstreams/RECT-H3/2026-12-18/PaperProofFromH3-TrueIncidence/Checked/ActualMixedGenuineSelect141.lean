import ActualMixedSectionPacket141

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {r a b c p k m n : ℕ}

/-- Combine genuine full-only radical lifts with the old genuine singleton
word; keep the radical velocity certificates in the mixed packet. -/
theorem trueMixedSelection141 (T : ConormalWord133 r a b c)
    (hT : ∀ z, IsConormal133 z (eval z ∘ T))
    (w : Word133 r a b c) (hw : WordEquivariant133 w)
    (hk : WordInKernel133 w) (hwitness : FirstWitness133 w)
    (hab : a ≤ b) (hbr : b ≤ r) (ha : p+2 ≤ a) (hb : p+2*(k-1) < b)
    (hsize : m ≤ p*n+k)
    (f : Fin p ↪ Fin r) (s : Fin k ↪ Fin r) (hsep : ∀ i, s i ∉ Set.range f)
    (t : Fin (p+k) ↪ Fin r) (ht : Set.range t = Set.range f ∪ Set.range s)
    (hfull : Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∃ U : Fin p × Fin n → PairIndex a b → ℂ,
      (∀ o, U o ∈ radical z (eval z ∘ T) (f o.1)) ∧
      LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z f).mkQ
        (pairLift (xAt z (f o.1)) (yAt z (f o.1)) (splitPair a b (U o)))))) :
    ∃ (l : Fin m → Fin r), (∀ o, l o ∈ Set.range t) ∧
      Contact.Generic (fun z : Marks r a b c → ℂ =>
        ∃ V : Fin m → PairIndex a b → ℂ,
        (∀ o, V o ∈ radical z (eval z ∘ T) (l o)) ∧
        LinearIndependent ℂ (fun o => (OutsideSelectedRadials133 z t).mkQ
          (pairLift (xAt z (l o)) (yAt z (l o)) (splitPair a b (V o))))) := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin m ↪ ((Fin p × Fin n) ⊕ Fin k)) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod] using hsize)
  let lab : ((Fin p × Fin n) ⊕ Fin k) → Fin r := Sum.elim (fun i => f i.1) s
  refine ⟨lab ∘ e, ?_, ?_⟩
  · intro l
    rw [ht, Function.comp_apply]
    cases e l with
    | inl i => exact Or.inl (Set.mem_range_self i.1)
    | inr i => exact Or.inr (Set.mem_range_self i)
  let ex : Fin r × Fin a ↪ Marks r a b c :=
    ⟨fun ij => .inl (ij.1,.inl ij.2), by
      rintro ⟨i,j⟩ ⟨h,l⟩ hEq
      simpa using hEq⟩
  let ey : Fin r × Fin b ↪ Marks r a b c :=
    ⟨fun ij => .inl (ij.1,.inr ij.2), by
      rintro ⟨i,j⟩ ⟨h,l⟩ hEq
      simpa using hEq⟩
  have hlen : ∃ z i, val xRows133 z i ≠ 0 ∧ val (uRows133 w) z i ∉
      span ℂ {val xRows133 z i} := by
    obtain ⟨z,i,hi⟩ := hwitness
    refine ⟨z,i,?_⟩
    rw [val_x133]
    exact hi
  have h₁ := Contact.generic_forall (fun i : Fin k => first_axis (@markAction r a b c)
    xRows133 (uRows133 w)
    (axes_span (hab.trans hbr) ex) equiv_x133 (equiv_u133 w hw)
    f (s i) (hsep i) (by simpa using ha)
    (one_nonradial (@markAction r a b c) xRows133 (uRows133 w)
      equiv_x133 (equiv_u133 w hw) hlen (s i)))
  have h₂ := Contact.generic_forall (fun i : Fin k => second_axis (@markAction r a b c)
    yRows133 (vRows133 w)
    (axes_span hbr ey) equiv_y133 (equiv_v133 w hw)
    f s i (hsep i) (by simpa using hb))
  apply (((hfull.and h₁).and h₂).and (max_rank28 (rawJac r a b c))).mono
  rintro z ⟨⟨⟨⟨U,hU,hi⟩,hx⟩,hy⟩,hmax⟩
  let V : ((Fin p × Fin n) ⊕ Fin k) → PairIndex a b → ℂ :=
    Sum.elim U (fun i => localPair (eval z ∘ w) (s i))
  refine ⟨V ∘ e, ?_, ?_⟩
  · intro o
    simp only [Function.comp_apply]
    cases e o with
    | inl l => exact hU l
    | inr i => exact true_radical z hmax (eval z ∘ T) (hT z) (eval z ∘ w) (hk z) (s i)
  · have er : Set.range (fun i => radial (xAt z (t i)) (yAt z (t i))) =
        Set.range (fun i => radial (xAt z (f i)) (yAt z (f i))) ∪
        Set.range (fun i => radial (xAt z (s i)) (yAt z (s i))) := by
      let R : Fin r → PairSpace a b := fun h => radial (xAt z h) (yAt z h)
      change Set.range (R ∘ t) = Set.range (R ∘ f) ∪ Set.range (R ∘ s)
      rw [Set.range_comp, Set.range_comp, Set.range_comp, ht, Set.image_union]
    simp only [val_x133] at hx
    simp only [val_y133] at hy
    have H := mixed_independent (xAt z ∘ f) (yAt z ∘ f)
      (fun o q => U o (.inl q)) (fun o q => U o (.inr q)) Prod.fst
      (xAt z ∘ s) (val (uRows133 w) z ∘ s)
      (yAt z ∘ s) (val (vRows133 w) z ∘ s)
      (fun i => (hx i).1) (fun i => (hx i).2) hy hi
    let P (q : Set (PairSpace a b)) : Prop :=
      LinearIndependent ℂ (fun o =>
        (span ℂ q).mkQ (pairLift (xAt z (lab o)) (yAt z (lab o)) (splitPair a b (V o))))
    have H' : P (Set.range (fun i => radial (xAt z (f i)) (yAt z (f i))) ∪
        Set.range (fun i => radial (xAt z (s i)) (yAt z (s i)))) := by
      unfold P
      let Q := span ℂ ((Set.range fun i => radial (xAt z (f i)) (yAt z (f i))) ∪
        Set.range fun i => radial (xAt z (s i)) (yAt z (s i)))
      have hEq : (fun o => Q.mkQ (pairLift (xAt z (lab o)) (yAt z (lab o))
          (splitPair a b (V o)))) =
        fun o => Q.mkQ (Sum.elim
          (fun d => lift (xAt z (f d.1)) (fun q => U d (.inl q)) (yAt z (f d.1)) (fun q => U d (.inr q)))
          (fun i => lift (xAt z (s i)) (val (uRows133 w) z (s i)) (yAt z (s i)) (val (vRows133 w) z (s i))) o) := by
        funext o
        cases o <;> rfl
      rw [hEq]
      exact H
    have Hw : P (Set.range (fun i => radial (xAt z (t i)) (yAt z (t i)))) := er.symm ▸ H'
    exact Hw.comp e e.injective

#print axioms trueMixedSelection141
end
end RectangularH3.FortyEight.Mixed
