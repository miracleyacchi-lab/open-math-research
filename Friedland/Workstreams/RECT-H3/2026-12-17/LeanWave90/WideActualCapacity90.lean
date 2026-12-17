import WideOldPoly84
import WideCapacity87

/-! The paper budget applied to the literal left-endpoint old family.
Owner and exception marks are protected together; exterior marks are
not included in the fixed radial capacity. -/
namespace RectangularH3.FortyEight.Wide67
open Module Matrix MvPolynomial
noncomputable section
variable {a b r s m L Y W F N E P n : ℕ}
variable {η ι : Type} {O : Finset (Fin r)} [Fintype ι]

theorem generic_left_capacity90
    (o : Fin (s+m) ↪ {i : Fin r // i ∈ O})
    (Q : ι → Fin b → Fin a → PriorPoly a b O η)
    (β : {i : Fin r // i ∈ O}) (u : Fin a → η) (v : Fin b → η) (τ : η)
    (hopen : Contact.Generic (fun z : PriorCoordinates a b O η → ℂ =>
      LinearIndependent ℂ (fun (i : Fin (s+m)) (k : Fin a) =>
        z (.inl (o i,.inl k)))))
    (hs : 1 ≤ s) (hL : L+2 = a+b) (hW : W = s*(s-1))
    (hE : E = s*L+Y) (hr : r+E = a*b) (hF : F+N = r)
    (hP : P ≤ Y+W) (hN : m*L ≤ N)
    (hcount : n+(Fintype.card ι+1)+(s+m) ≤ F+P) :
    Contact.Generic (fun z => finrank ℂ (oldSpace (leftOld84 o Q β u v τ) z) + n ≤ a*b) := by
  apply hopen.mono
  intro z hz
  let e : PriorCoordinates a b O η ↪ RawMarks a b r η := priorEmbedding O
  let raw : RawMarks a b r η → ℂ := Function.extend e z 0
  have hraw : raw ∘ e = z := funext (e.injective.extend_apply z 0)
  let Z : TripleMarks28 r a b 0 → ℂ := Sum.elim (raw ∘ Sum.inl) (fun _ => 0)
  have hZ : ∀ t : Marks25 r a b, Z (.inl t) = raw (.inl t) := fun _ => rfl
  have hX : LinearIndependent ℂ (xMark28 Z ∘ ownerLabels84 o) := by
    have h : (xMark28 Z ∘ ownerLabels84 o) =
        (fun (i : Fin (s+m)) (k : Fin a) => z (.inl (o i,.inl k))) := by
      funext i k
      exact congrFun hraw (.inl (o i,.inl k))
    rw [h]
    exact hz
  have h := rank_leftOld84 o Q β u v τ raw Z hZ hX
  change finrank ℂ (oldSpace (leftOld84 o Q β u v τ) (raw ∘ e)) +
    (s+m)*(s+m) ≤ (s+m)*(a+b)+Fintype.card ι+1 at h
  rw [hraw,add_assoc] at h
  exact fixed_capacity87 hs hL hW hE hr hF hP hN hcount h

#print axioms generic_left_capacity90
end
end RectangularH3.FortyEight.Wide67
