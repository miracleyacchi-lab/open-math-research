import SplitCyclicSeats159
import SplitFixedSeats160

namespace RectangularH3.SmallWide.Paired186
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split160
noncomputable section

variable {a c r : ℕ} {M : Fin a → ℕ}

abbrev thirdDim (M : Fin a → ℕ) (next : Equiv.Perm (Fin a)) (g : Fin a) :=
  M g + M (next.symm g)

def thirdHead (R : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (nf : ∀ g, next g ≠ g) (g : Fin a) :
    Fin (thirdDim M next g) ↪ Fin r :=
  ⟨cyclicThirdLabel97 R next g, cyclic_third_labels_inj97 R next nf g⟩

theorem third_head_exterior_disjoint
    (R : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (nf : ∀ g, next g ≠ g) (g : Fin a)
    (i : Fin (thirdDim M next g)) (j : Exterior R next g) :
    thirdHead R next nf g i ≠ j.val := by
  intro h
  change cyclicThirdLabel97 R next g i = j.val at h
  unfold cyclicThirdLabel97 at h
  cases hi : (finSumFinEquiv (m:=M g) (n:=M (next.symm g))).symm i with
  | inl k =>
    rw [hi] at h
    change R ⟨g,k⟩ = j.val at h
    exact j.property.1 (by rw [←h,R.symm_apply_apply])
  | inr k =>
    rw [hi] at h
    change R ⟨next.symm g,k⟩ = j.val at h
    exact j.property.2 (by rw [←h,R.symm_apply_apply])

/-- The coordinate assignment specializes the *fixed polynomial chart*
for the actual cyclic head, at arbitrary carrier sizes. -/
theorem specialize_receipt_third
    (R : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (nf : ∀ g, next g ≠ g) (g : Fin a)
    (T : Fin (thirdDim M next g) ⊕ Fin (c-thirdDim M next g) ≃ Fin c)
    (slot : Fin r → Fin (c-thirdDim M next g))
    {I : Type*} (seat : I → Fin (c-thirdDim M next g))
    {k : ℕ} (marks : I → Fin k → Fin r)
    (exterior : ∀ i j, (R.symm (marks i j)).1 ≠ g ∧
      (R.symm (marks i j)).1 ≠ next.symm g)
    (fitsSeat : ∀ i j, slot (marks i j) = seat i) :
    ∃ p : RawVar r c → ℂ,
      (pivotBlock T ((markRows (b:=c) (thirdHead R next nf g)).map (eval p))).det = 1 ∧
      ∀ i j, vecMul (fun l => p (marks i j,l))
        ((polyHead T (markRows (thirdHead R next nf g))).map (eval p)) = axis (seat i) := by
  let outside : Exterior R next g ↪ Fin r := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨p,hp,h⟩ := specialize_fixed_seats T (thirdHead R next nf g)
    outside (third_head_exterior_disjoint R next nf g) (fun t => slot t.val)
  refine ⟨p,hp,fun i j => ?_⟩
  let t : Exterior R next g := ⟨marks i j,exterior i j⟩
  exact (h t).trans (congrArg axis (fitsSeat i j))

#print axioms specialize_receipt_third
end
end RectangularH3.SmallWide.Paired186
