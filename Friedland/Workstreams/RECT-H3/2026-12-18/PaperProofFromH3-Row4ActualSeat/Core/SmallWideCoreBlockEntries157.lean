import SmallWideCoreReducedEntry157

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section

variable {K : Type*} [CommSemiring K] {p k n m R s G : ℕ}
    (x : Fin R → Fin p → K) (y : Fin R → Fin n → K)
    (F : Fin p → Fin m → Fin G → K) (extra : Fin R → Fin p → Fin G → K)
    (J : Matrix (Fin R) (Fin s) K)

theorem reduced_singular_entry157 (l : Fin R) (j : Fin m) (r : Fin s) (d : Fin G) :
    (coreOrderedMatrix151 (k := k) x y F extra * liftKernelColumns151 J :
      Matrix (OrderedRows151 p k n m R G) (Fin s × Fin G) K)
        (.inr (.inr (.inl (l,j)))) (r,d) =
      (∑ i, x l i * F i j d) * J l r := by
  rw [core_reduced_entry157]
  simp [coreOrderedMatrix151,ite_mul,Finset.sum_ite_eq']

theorem reduced_selected_entry157 (i : Selected151 p k) (u : Fin n) (j : Fin m)
    (r : Fin s) (d : Fin G) :
    (coreOrderedMatrix151 (k := k) x y F extra * liftKernelColumns151 J :
      Matrix (OrderedRows151 p k n m R G) (Fin s × Fin G) K)
        (.inr (.inl (i,u,j))) (r,d) =
      (∑ l, x l i.val * y l u * J l r) * F i.val j d := by
  rw [core_reduced_entry157,Finset.sum_mul]
  simp only [coreOrderedMatrix151]
  apply Finset.sum_congr rfl
  intro l _
  ac_rfl

#print axioms reduced_singular_entry157
#print axioms reduced_selected_entry157
end
end RectangularH3.FortyEight.SmallWide
