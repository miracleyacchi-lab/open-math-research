import EarlyClassRoster96
import EarlyFullConsecutivePackets96

/-! THIRD_GAP §§2–3: apply the checked physical class route to each class
in the original cyclic roster. The forbidden full target is the successor
of the original sender label, not the successor in the smaller class list. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators
noncomputable section

def classSourceRelabel96 {n : ℕ} {J I : Type} (d : I → J) (M : I → ℕ)
    {j : J} (cls : Fin n ≃ {i : I // d i = j}) :
    (Σ i : Fin n, Fin (M (cls i).1)) ≃ ClassSource96 d M j :=
  Equiv.sigmaCongrLeft (β := fun u : {i : I // d i = j} => Fin (M u.1)) cls

theorem classSourceRelabel_marks96 {n : ℕ} {J I : Type} (d : I → J) (M : I → ℕ)
    {j : J} (cls : Fin n ≃ {i : I // d i = j})
    (u : Σ i : Fin n, Fin (M (cls i).1)) :
    (classSourceRelabel96 d M cls u).1 = cls u.1 ∧
    (classSourceRelabel96 d M cls u).2.val = u.2.val := ⟨rfl,rfl⟩

theorem physical_multiclass96 {a : ℕ} {J I : Type}
    (ha : 8 ≤ a) (label : I ↪ Fin a) (d : I → J) (M : I → ℕ) (Q : J → Fin a → ℕ)
    (n P Smax Qmax : J → ℕ)
    (cls : ∀ j, Fin (n j) ≃ {i : I // d i = j})
    (hn : ∀ j, 4 ≤ n j) (hna : ∀ j, n j ≤ a) (hP : ∀ j, 0 < P j)
    (hS : ∀ j i, M (cls j i).1 ≤ Smax j) (hQ : ∀ j g, Q j g ≤ Qmax j)
    (balance : ∀ j, (∑ i, M (cls j i).1) = ∑ g, Q j g)
    (hminS : ∀ j i, ((a-1)/n j+2)*(2*P j-1) ≤ M (cls j i).1)
    (hminQ : ∀ j g, 2*(2*P j-1) ≤ Q j g)
    (h₁ : ∀ j, (a+n j-1)*(2*P j-1)+(Smax j+2*Qmax j) ≤ ∑ g, Q j g)
    (h₂ : ∀ j, (a+n j-1)*(2*P j-1)+(2*Smax j+Qmax j) ≤ ∑ g, Q j g) :
    ∃ E : (Σ g : Fin a, Σ j : J, Fin (Q j g)) ≃ (Σ i : I, Fin (M i)),
      (∀ u, d (E u).1 = u.2.1 ∧
        label (E u).1 ≠ u.1 ∧ finRotate a (label (E u).1) ≠ u.1) ∧
      (∀ u, (E.symm u).2.1 = d u.1) := by
  classical
  let own (j : J) : Fin (n j) ↪ Fin a :=
    ((cls j).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩).trans label
  have routes (j : J) : ∃ r : ClassDest96 Q j ↪ ClassSource96 d M j,
      Function.Surjective r ∧ ∀ u, label (r u).1.1 ≠ u.1 ∧ finRotate a (label (r u).1.1) ≠ u.1 := by
    obtain ⟨_,_,_,_,_,r,_,hr,_⟩ := physical_paid_consecutive_full_packets96 (hn j) ha (hna j) (hP j)
      (own j) (fun i => M (cls j i).1) (Q j) (Smax j) (Qmax j)
      (hS j) (hQ j) (balance j) (hminS j) (hminQ j) (h₁ j) (h₂ j)
    let re : (Σ i : Fin (n j), Fin (M (cls j i).1)) ≃ ClassSource96 d M j :=
      classSourceRelabel96 d M (cls j)
    refine ⟨r.toEmbedding.trans re.toEmbedding, re.surjective.comp r.surjective, ?_⟩
    intro u
    exact hr u
  choose r onto legal using routes
  obtain ⟨E,hE,hTag,_⟩ := from_physical_class_routes96 d M Q r onto
    (fun i g => label i ≠ g ∧ finRotate a (label i) ≠ g) legal
  exact ⟨E,hE,hTag⟩

#print axioms classSourceRelabel_marks96
#print axioms physical_multiclass96
end
end RectangularH3.EarlyTransport46
