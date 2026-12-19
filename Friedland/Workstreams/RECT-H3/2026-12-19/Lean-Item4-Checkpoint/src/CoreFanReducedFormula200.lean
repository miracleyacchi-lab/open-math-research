import SmallWideCoreBlockEntries157

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators

def coreReducedFast200 {K : Type*} [CommSemiring K] {p k n m R s G : ℕ}
    (x : Fin R → Fin p → K) (y : Fin R → Fin n → K) (F : Fin p → Fin m → Fin G → K)
    (extra : Fin R → Fin p → Fin G → K) (J : Matrix (Fin R) (Fin s) K)
    (e : OrderedRows151 p k n m R G) (j : Fin s × Fin G) : K :=
  match e with
  | .inl (i,u,d) => if j.2=d then ∑ l, x l i.val * y l u * J l j.1 else 0
  | .inr (.inl (i,u,v)) => (∑ l, x l i.val * y l u * J l j.1) * F i.val v j.2
  | .inr (.inr (.inl (l,v))) => (∑ i, x l i * F i v j.2) * J l j.1
  | .inr (.inr (.inr (l,i))) => extra l i j.2 * J l j.1

theorem core_reduced_fast200 {K : Type*} [CommSemiring K] {p k n m R s G : ℕ}
    (x : Fin R → Fin p → K) (y : Fin R → Fin n → K) (F : Fin p → Fin m → Fin G → K)
    (extra : Fin R → Fin p → Fin G → K) (J : Matrix (Fin R) (Fin s) K)
    (e : OrderedRows151 p k n m R G) (j : Fin s × Fin G) :
    (coreOrderedMatrix151 (k:=k) x y F extra * liftKernelColumns151 J :
      Matrix (OrderedRows151 p k n m R G) (Fin s × Fin G) K) e j =
      coreReducedFast200 x y F extra J e j := by
  classical
  rcases e with ⟨i,u,d⟩|⟨i,u,v⟩|⟨l,v⟩|⟨l,i⟩
  · rw [core_reduced_entry157]
    by_cases he : j.2=d <;> simp [coreOrderedMatrix151,coreReducedFast200,he]
  · exact reduced_selected_entry157 x y F extra J i u v j.1 j.2
  · exact reduced_singular_entry157 x y F extra J l v j.1 j.2
  · rw [core_reduced_entry157]
    simp [coreOrderedMatrix151,coreReducedFast200,ite_mul,Finset.sum_ite_eq']

#print axioms core_reduced_fast200
end RectangularH3.FortyEight.SmallWide
