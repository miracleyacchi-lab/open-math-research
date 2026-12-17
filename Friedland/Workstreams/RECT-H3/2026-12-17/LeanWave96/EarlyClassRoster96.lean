import EarlyFullPaidPackets95

/-! THIRD_GAP §2, simultaneous class assembly on the actual sender labels.
There is a single physical source roster; the class tag there is determined
by the original sender, not a newly allocated independent copy. -/
namespace RectangularH3.EarlyTransport46
noncomputable section
variable {J I G : Type} (d : I → J) (M : I → ℕ) (Q : J → G → ℕ)

abbrev ClassSource96 (j : J) := Σ i : {i : I // d i = j}, Fin (M i.1)
abbrev ClassDest96 (j : J) := Σ g : G, Fin (Q j g)

/-- Partition the actual original finite sigma roster by sender class. -/
def originalClassRoster96 : (Σ j : J, ClassSource96 d M j) ≃ (Σ i : I, Fin (M i)) where
  toFun u := ⟨u.2.1.1,u.2.2⟩
  invFun u := ⟨d u.1, ⟨⟨u.1,rfl⟩,u.2⟩⟩
  left_inv := by
    rintro ⟨j,⟨⟨i,h⟩,k⟩⟩
    cases h
    rfl
  right_inv := by rintro ⟨i,k⟩; rfl

/-- Keep the receiver index outermost, as in the consecutively placed
per-class slot lists of THIRD_GAP. -/
def receiverClassRoster96 :
    (Σ g : G, Σ j : J, Fin (Q j g)) ≃ (Σ j : J, ClassDest96 Q j) where
  toFun u := ⟨u.2.1,⟨u.1,u.2.2⟩⟩
  invFun u := ⟨u.2.1,⟨u.1,u.2.2⟩⟩
  left_inv := by rintro ⟨g,j,k⟩; rfl
  right_inv := by rintro ⟨j,g,k⟩; rfl

def classAllocation96 (route : ∀ j, ClassDest96 Q j ≃ ClassSource96 d M j) :
    (Σ g : G, Σ j : J, Fin (Q j g)) ≃ (Σ i : I, Fin (M i)) :=
  (receiverClassRoster96 Q).trans
    ((Equiv.sigmaCongrRight route).trans (originalClassRoster96 d M))

theorem class_allocation_exact96
    (route : ∀ j, ClassDest96 Q j ≃ ClassSource96 d M j)
    (allowed : I → G → Prop)
    (legal : ∀ j (u : ClassDest96 Q j), allowed (route j u).1.1 u.1) :
    (∀ u, d ((classAllocation96 d M Q route) u).1 = u.2.1 ∧
        allowed ((classAllocation96 d M Q route) u).1 u.1) ∧
      (∀ u, ((classAllocation96 d M Q route).symm u).2.1 = d u.1) ∧
      (∀ j (g : G) (k : Fin (Q j g)),
        (classAllocation96 d M Q route) ⟨g, j, k⟩ =
          ⟨(route j ⟨g,k⟩).1.1, (route j ⟨g,k⟩).2⟩) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨g,j,k⟩
    exact ⟨(route j ⟨g,k⟩).1.2, legal j ⟨g,k⟩⟩
  · intro u
    rfl
  · intros
    rfl

/-- Directly accepts the injection and surjectivity output of the proved
per-class construction, retaining its exact paid/residual physical labels. -/
theorem from_physical_class_routes96
    (route : ∀ j, ClassDest96 Q j ↪ ClassSource96 d M j)
    (onto : ∀ j, Function.Surjective (route j))
    (allowed : I → G → Prop)
    (legal : ∀ j (u : ClassDest96 Q j), allowed (route j u).1.1 u.1) :
    ∃ E : (Σ g : G, Σ j : J, Fin (Q j g)) ≃ (Σ i : I, Fin (M i)),
    (∀ u, d (E u).1 = u.2.1 ∧ allowed (E u).1 u.1) ∧
    (∀ u, (E.symm u).2.1 = d u.1) ∧
    (∀ j (g : G) (k : Fin (Q j g)),
      E ⟨g,j,k⟩ = ⟨(route j ⟨g,k⟩).1.1,(route j ⟨g,k⟩).2⟩) := by
  let R := fun j => Equiv.ofBijective (route j) ⟨(route j).injective,onto j⟩
  exact ⟨classAllocation96 d M Q R, class_allocation_exact96 d M Q R allowed legal⟩

#print axioms class_allocation_exact96
#print axioms from_physical_class_routes96
end
end RectangularH3.EarlyTransport46
