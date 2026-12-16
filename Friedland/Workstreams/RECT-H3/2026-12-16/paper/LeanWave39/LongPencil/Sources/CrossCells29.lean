import ErasedSpan29

/-! A k-cross and q disjoint complementary cells give explicit
    coordinate columns of the pair tangents plus radial labels. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b r k q : ℕ}

abbrev CrossIndex29 (a b k q : ℕ) :=
  (Fin k × Fin b) ⊕ (Fin (a-k) × Fin k) ⊕ Fin q

def crossCells29 (x : Fin k ↪ Fin a) (y : Fin k ↪ Fin b)
    (X : Fin (a-k) ↪ Fin a) (Y : Fin (b-k) ↪ Fin b)
    (e : Fin q ↪ Fin (a-k) × Fin (b-k)) :
    CrossIndex29 a b k q → Fin b × Fin a :=
  Sum.elim (fun z => (z.2,x z.1)) (Sum.elim (fun z => (y z.2,X z.1))
    (fun l => (Y (e l).2,X (e l).1)))

theorem cross_cells_inj29 (x : Fin k ↪ Fin a) (y : Fin k ↪ Fin b)
    (X : Fin (a-k) ↪ Fin a) (Y : Fin (b-k) ↪ Fin b)
    (e : Fin q ↪ Fin (a-k) × Fin (b-k))
    (hx : (Set.range x)ᶜ = Set.range X) (hy : (Set.range y)ᶜ = Set.range Y) :
    Function.Injective (crossCells29 x y X Y e) := by
  have xx (i j) : x i ≠ X j := by
    intro he
    have hm : X j ∈ (Set.range x)ᶜ := hx.symm ▸ Set.mem_range_self j
    exact hm ⟨i,he⟩
  have yy (i j) : y i ≠ Y j := by
    intro he
    have hm : Y j ∈ (Set.range y)ᶜ := hy.symm ▸ Set.mem_range_self j
    exact hm ⟨i,he⟩
  rintro (⟨i,j⟩|⟨i,j⟩|l) (⟨n,m⟩|⟨n,m⟩|v) h
  · simpa [crossCells29,x.injective.eq_iff,and_comm] using h
  · exact False.elim (xx _ _ (congrArg Prod.snd h))
  · exact False.elim (xx _ _ (congrArg Prod.snd h))
  · exact False.elim (xx _ _ (congrArg Prod.snd h.symm))
  · simpa [crossCells29,X.injective.eq_iff,y.injective.eq_iff,and_comm] using h
  · exact False.elim (yy _ _ (congrArg Prod.fst h))
  · exact False.elim (xx _ _ (congrArg Prod.snd h.symm))
  · exact False.elim (yy _ _ (congrArg Prod.fst h.symm))
  · exact congrArg Sum.inr (congrArg Sum.inr (e.injective
      (Prod.ext (X.injective (congrArg Prod.snd h)) (Y.injective (congrArg Prod.fst h)))))

theorem cross_marks29 (t : Fin k ↪ Fin r) (u : Fin q ↪ Fin r)
    (hu : ∀ i j, t i ≠ u j)
    (x : Fin k ↪ Fin a) (y : Fin k ↪ Fin b)
    (X : Fin (a-k) ↪ Fin a) (Y : Fin (b-k) ↪ Fin b)
    (e : Fin q ↪ Fin (a-k) × Fin (b-k)) :
    ∃ z : Marks25 r a b → ℂ,
      (∀ i l, z (t i,.inl l) = if l = x i then 1 else 0) ∧
      (∀ i j, z (t i,.inr j) = if j = y i then 1 else 0) ∧
      (∀ i l, z (u i,.inl l) = if l = X (e i).1 then 1 else 0) ∧
      (∀ i j, z (u i,.inr j) = if j = Y (e i).2 then 1 else 0) := by
  classical
  let f := Sum.elim t u
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (t.injective h)
    · exact False.elim (hu i j h)
    · exact False.elim (hu j i h.symm)
    · exact congrArg Sum.inr (u.injective h)
  let A := Sum.elim x (fun i => X (e i).1)
  let B := Sum.elim y (fun i => Y (e i).2)
  let g := fun i => Sum.elim (fun l => if l = A i then (1:ℂ) else 0)
    (fun j => if j = B i then (1:ℂ) else 0)
  let z : Marks25 r a b → ℂ := fun p => Function.extend f g 0 p.1 p.2
  have he (i) (v) : z (f i,v) = g i v := congrFun (hf.extend_apply g 0 i) v
  exact ⟨z,fun i l => he (.inl i) (.inl l),fun i j => he (.inl i) (.inr j),
    fun i l => he (.inr i) (.inl l),fun i j => he (.inr i) (.inr j)⟩

#print axioms cross_cells_inj29
#print axioms cross_marks29
end
end RectangularH3.FortyEight
