import CrossCells29

/-! A common open where an explicit list of tangent and radial columns
    attains its full size. The remaining marks are unrestricted. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b r k q : ℕ}

def crossMatrix29 (t : Fin k ↪ Fin r) (u : Fin q ↪ Fin r)
    (A : Fin (a-k) ↪ Fin a) :
    Matrix (Fin b × Fin a) (CrossIndex29 a b k q) (MvPolynomial (Marks25 r a b) ℂ) :=
  Matrix.of fun (j,l) => Sum.elim
    (fun v => if j = v.2 then X (t v.1,.inl l) else 0) (Sum.elim
    (fun v => if l = A v.1 then X (t v.2,.inr j) else 0)
    (fun v => X (u v,.inr j) * X (u v,.inl l)))

theorem cross_open29 (t : Fin k ↪ Fin r) (u : Fin q ↪ Fin r)
    (hu : ∀ i j, t i ≠ u j)
    (x : Fin k ↪ Fin a) (y : Fin k ↪ Fin b)
    (A : Fin (a-k) ↪ Fin a) (B : Fin (b-k) ↪ Fin b)
    (e : Fin q ↪ Fin (a-k) × Fin (b-k))
    (hx : (Set.range x)ᶜ = Set.range A) (hy : (Set.range y)ᶜ = Set.range B) :
    Contact.Generic (fun z : Marks25 r a b → ℂ =>
      LinearIndependent ℂ ((crossMatrix29 t u A).map (eval z)).col) := by
  classical
  obtain ⟨z,hx',hy',hA,hB⟩ := cross_marks29 t u hu x y A B e
  have hi := cross_cells_inj29 x y A B e hx hy
  apply independent_open28 _ z
  have he : ((crossMatrix29 t u A).map (eval z)).col =
      (fun i : Fin b × Fin a => Pi.single i (1 : ℂ)) ∘ crossCells29 x y A B e := by
    funext v ⟨j,l⟩
    rcases v with ⟨i,n⟩|⟨i,n⟩|i
    · by_cases h : j = n <;>
        simp [crossMatrix29,crossCells29,Pi.single_apply,h,hx']
    · by_cases h : l = A i <;>
        simp [crossMatrix29,crossCells29,Pi.single_apply,h,hy']
    · by_cases h : j = B (e i).2 <;>
        simp [crossMatrix29,crossCells29,Pi.single_apply,h,hA,hB]
  rw [he]
  exact (Pi.linearIndependent_single_one (Fin b × Fin a) ℂ).comp _ hi

def crossSpace29 (z : Marks25 r a b → ℂ) (t : Fin k ↪ Fin r) :=
  Submodule.span ℂ (Set.range (Radial25 z)) ⊔
    ⨆ i, LinearMap.range (pairMap28 z (t i))

theorem cross_columns29 (t : Fin k ↪ Fin r) (u : Fin q ↪ Fin r)
    (A : Fin (a-k) ↪ Fin a) (z : Marks25 r a b → ℂ) :
    LinearMap.range ((crossMatrix29 t u A).map (eval z)).mulVecLin ≤
      (crossSpace29 z t).map (flat28 a b) := by
  rw [Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,n⟩|⟨i,n⟩|i,rfl⟩
  · refine ⟨_,Submodule.mem_sup_right
      ((le_iSup (fun j => LinearMap.range (pairMap28 z (t j))) i)
        ⟨(0,Pi.single n 1),rfl⟩),?_⟩
    funext ⟨j,l⟩
    by_cases h : j=n <;> simp [crossMatrix29,flat28,pairMap28,Pi.single_apply,h]
  · refine ⟨_,Submodule.mem_sup_right
      ((le_iSup (fun j => LinearMap.range (pairMap28 z (t j))) n)
        ⟨(Pi.single (A i) 1,0),rfl⟩),?_⟩
    funext ⟨j,l⟩
    by_cases h : l=A i <;> simp [crossMatrix29,flat28,pairMap28,Pi.single_apply,h]
  · refine ⟨_,Submodule.mem_sup_left (Submodule.subset_span
      (Set.mem_range_self (f := Radial25 z) (u i))),?_⟩
    funext ⟨j,l⟩
    simp [crossMatrix29,flat28,Radial25]

#print axioms cross_open29
#print axioms cross_columns29
end
end RectangularH3.FortyEight
