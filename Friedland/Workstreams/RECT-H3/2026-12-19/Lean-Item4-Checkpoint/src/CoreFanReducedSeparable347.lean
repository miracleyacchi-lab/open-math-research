import CoreFanReducedFormula200

namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {p k n m R s G : ℕ}

def coreReducedFactorLeft347
    (x : Fin R → Fin p → K) (y : Fin R → Fin n → K) (J : Matrix (Fin R) (Fin s) K)
    (e : OrderedRows151 p k n m R G) (t : Fin s) : K :=
  match e with
  | .inl (i,u,_) => ∑ l, x l i.val * y l u * J l t
  | .inr (.inl (i,u,_)) => ∑ l, x l i.val * y l u * J l t
  | .inr (.inr (.inl (l,_))) => J l t
  | .inr (.inr (.inr (l,_))) => J l t

def coreReducedFactorRight347
    (x : Fin R → Fin p → K) (F : Fin p → Fin m → Fin G → K)
    (extra : Fin R → Fin p → Fin G → K)
    (e : OrderedRows151 p k n m R G) (d : Fin G) : K :=
  match e with
  | .inl (_,_,d') => if d=d' then 1 else 0
  | .inr (.inl (i,_,v)) => F i.val v d
  | .inr (.inr (.inl (l,v))) => ∑ i, x l i * F i v d
  | .inr (.inr (.inr (l,i))) => extra l i d

theorem core_reduced_separable347
    (x : Fin R → Fin p → K) (y : Fin R → Fin n → K) (F : Fin p → Fin m → Fin G → K)
    (extra : Fin R → Fin p → Fin G → K) (J : Matrix (Fin R) (Fin s) K)
    (e : OrderedRows151 p k n m R G) (j : Fin s × Fin G) :
    (coreOrderedMatrix151 (k:=k) x y F extra * liftKernelColumns151 J :
      Matrix (OrderedRows151 p k n m R G) (Fin s × Fin G) K) e j =
      coreReducedFactorLeft347 x y J e j.1 * coreReducedFactorRight347 x F extra e j.2 := by
  rw [core_reduced_fast200]
  rcases e with ⟨i,u,d⟩|⟨i,u,v⟩|⟨l,v⟩|⟨l,i⟩
  · by_cases he : j.2=d <;>
      simp [coreReducedFast200, coreReducedFactorLeft347, coreReducedFactorRight347, he]
  · rfl
  · exact mul_comm _ _
  · exact mul_comm _ _

#print axioms core_reduced_separable347
end RectangularH3.FortyEight.SmallWide
