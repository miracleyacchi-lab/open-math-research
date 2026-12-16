import DirectedHessian38
import CrossRank29
/-! Fixed-arm rank at every selected set of labels. The radial
complement spends only (a−p)b positions, not (a−p)(b−p). -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b r p N : ℕ}

abbrev AxIndex40 (p b N : ℕ) := (Fin p × Fin b) ⊕ Fin N

def axisCells40 (x : Fin p ↪ Fin a) (A : Fin (a-p) ↪ Fin a)
    (e : Fin N ↪ Fin (a-p) × Fin b) : AxIndex40 p b N → Fin b × Fin a :=
  Sum.elim (fun v => (v.2,x v.1)) (fun v => ((e v).2,A (e v).1))

theorem axis_inj40 (x : Fin p ↪ Fin a) (A : Fin (a-p) ↪ Fin a)
    (e : Fin N ↪ Fin (a-p) × Fin b) (hx : (Set.range A)ᶜ = Set.range x) :
    Function.Injective (axisCells40 x A e) := by
  have xx (i j) : x i ≠ A j := by
    intro he
    have hm : x i ∈ (Set.range A)ᶜ := by rw [hx];exact Set.mem_range_self i
    exact hm ⟨j,he.symm⟩
  rintro (⟨i,j⟩|l) (⟨n,m⟩|k) h
  · simpa [axisCells40,x.injective.eq_iff,and_comm] using h
  · exact False.elim (xx _ _ (congrArg Prod.snd h))
  · exact False.elim (xx _ _ (congrArg Prod.snd h.symm))
  · exact congrArg Sum.inr (e.injective
      (Prod.ext (A.injective (congrArg Prod.snd h)) (congrArg Prod.fst h)))

def axisMatrix40 (a b : ℕ) (t : Fin p ↪ Fin r) (u : Fin N ↪ Fin r) :
    Matrix (Fin b × Fin a) (AxIndex40 p b N) (MvPolynomial (Marks25 r a b) ℂ) :=
  Matrix.of fun (j,l) => Sum.elim
    (fun v => if j = v.2 then X (t v.1,.inl l) else 0)
    (fun v => X (u v,.inr j) * X (u v,.inl l))

theorem axis_open40 (t : Fin p ↪ Fin r) (u : Fin N ↪ Fin r)
    (hu : ∀ i j, t i ≠ u j) (hp : p≤a) (hN : N≤(a-p)*b) :
    Contact.Generic (fun z : Marks25 r a b → ℂ =>
      LinearIndependent ℂ ((axisMatrix40 a b t u).map (eval z)).col) := by
  classical
  obtain ⟨x,A,hx⟩ := owner_partition28 hp
  obtain ⟨e⟩ : Nonempty (Fin N ↪ Fin (a-p) × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_prod,Fintype.card_fin] using hN)
  let f := Sum.elim t u
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (t.injective h)
    · exact False.elim (hu i j h)
    · exact False.elim (hu j i h.symm)
    · exact congrArg Sum.inr (u.injective h)
  let B := Sum.elim x (fun i => A (e i).1)
  let C : Fin p ⊕ Fin N → Fin b → ℂ := Sum.elim 0
    (fun i j => if j=(e i).2 then 1 else 0)
  let g := fun i => Sum.elim (fun l => if l=B i then (1:ℂ) else 0) (C i)
  let z : Marks25 r a b → ℂ := fun d => Function.extend f g 0 d.1 d.2
  have he (i v) : z (f i,v) = g i v := congrFun (hf.extend_apply g 0 i) v
  have h₁ (i l) : z (t i,.inl l) = if l=x i then 1 else 0 := he (.inl i) (.inl l)
  have h₂ (i l) : z (u i,.inl l) = if l=A (e i).1 then 1 else 0 := he (.inr i) (.inl l)
  have h₃ (i j) : z (u i,.inr j) = if j=(e i).2 then 1 else 0 := he (.inr i) (.inr j)
  apply independent_open28 _ z
  have hm : ((axisMatrix40 a b t u).map (eval z)).col =
      (fun i : Fin b × Fin a => Pi.single i (1 : ℂ)) ∘ axisCells40 x A e := by
    funext v ⟨j,l⟩
    rcases v with ⟨i,n⟩|i
    · by_cases h : j=n <;> simp [axisMatrix40,axisCells40,Pi.single_apply,h,h₁]
    · by_cases h : j=(e i).2 <;> simp [axisMatrix40,axisCells40,Pi.single_apply,h,h₂,h₃]
  rw [hm]
  exact (Pi.linearIndependent_single_one (Fin b × Fin a) ℂ).comp _ (axis_inj40 x A e hx)

def right40 (z : Marks25 r a b → ℂ) (i : Fin r) :
    (Fin b → ℂ) →ₗ[ℂ] Pair31 a b where
  toFun y j k := y j * z (i,.inl k)
  map_add' x y := by funext j k;simp [add_mul]
  map_smul' s x := by funext j k;simp [mul_assoc]

def AxisTest40 (p : ℕ) (z : Marks25 r a b → ℂ) : Prop :=
  ∀ (t : Fin p ↪ Fin r) (S : Submodule ℂ (Pair31 a b)), (∀ i, Radial25 z i ∈ S) →
    p*b + (r-p) ≤ finrank ℂ S +
      ∑ i, finrank ℂ (LinearMap.range (S.mkQ.comp (right40 z (t i))))

theorem right_test40 (hp : p≤a) (hN : r-p≤(a-p)*b) :
    Contact.Generic (AxisTest40 (r:=r) (a:=a) (b:=b) p) := by
  classical
  apply Contact.generic_forall
  intro t
  let D := (Set.range t)ᶜ
  have hd : Fintype.card D = r-p := by
    unfold D
    rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨v⟩ : Nonempty (Fin (r-p) ↪ D) :=
    Function.Embedding.nonempty_of_card_le (by rw [hd,Fintype.card_fin])
  let u := v.trans (⟨Subtype.val,Subtype.val_injective⟩ : D ↪ Fin r)
  have hu (i j) : t i ≠ u j := fun h => (v j).property ⟨i,h⟩
  apply (axis_open40 t u hu hp hN).mono
  intro z hz S hS
  let T := fun i => LinearMap.range (right40 z (t i))
  let W := S ⊔ ⨆ i, T i
  have hl : LinearMap.range ((axisMatrix40 a b t u).map (eval z)).mulVecLin ≤
      W.map (flat28 a b) := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,n⟩|i,rfl⟩
    · refine ⟨_,Submodule.mem_sup_right ((le_iSup T i) ⟨Pi.single n 1,rfl⟩),?_⟩
      funext ⟨j,l⟩
      by_cases h : j=n <;> simp [axisMatrix40,flat28,right40,Pi.single_apply,h]
    · refine ⟨_,Submodule.mem_sup_left (hS (u i)),?_⟩
      funext ⟨j,l⟩
      simp [axisMatrix40,flat28,Radial25]
  have hinj : Function.Injective (flat28 a b) := by
    intro f g he
    funext j l
    exact congrFun he (j,l)
  have he := (Submodule.equivMapOfInjective (flat28 a b) hinj W).finrank_eq
  have hm := Submodule.finrank_mono hl
  rw [← he,Matrix.range_mulVecLin,finrank_span_eq_card hz] at hm
  simp only [AxIndex40,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at hm
  have hQ : W.map S.mkQ ≤ ⨆ i, (T i).map S.mkQ := by
    apply Submodule.map_le_iff_le_comap.mpr
    refine sup_le (Submodule.le_comap_mkQ _ _) (iSup_le ?_)
    intro i
    exact Submodule.map_le_iff_le_comap.mp (le_iSup (fun j => (T j).map S.mkQ) i)
  have h' := (Submodule.finrank_mono hQ).trans (total_rank29 (fun i => (T i).map S.mkQ))
  have he' := quotient_above28 W S le_sup_left
  rw [Nat.add_comm] at he'
  refine hm.trans (he'.ge.trans (Nat.add_le_add_left (h'.trans ?_) _))
  apply Finset.sum_le_sum
  intro i _
  apply Submodule.finrank_mono
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨x,rfl⟩

#print axioms axis_inj40
#print axioms axis_open40
#print axioms right_test40
end
end RectangularH3.FortyEight
