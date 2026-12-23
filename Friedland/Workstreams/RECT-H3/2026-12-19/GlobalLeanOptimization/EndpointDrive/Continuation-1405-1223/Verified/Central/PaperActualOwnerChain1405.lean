import HigherActualPureCoreAppend1159Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- The actual row set after n consecutive one-block append operations.
Unlike the old H=3 two-edge iteration, its length can be H-1 for each
owner, with an edge parent chosen from the rows already present. -/
def paperOwnerRows1405 (I : Type*) : ℕ → Type _
  | 0 => I
  | n+1 => paperOwnerRows1405 I n ⊕ Unit

instance paperOwnerRowsFintype1405 {I : Type*} [Fintype I] (n : ℕ) :
    Fintype (paperOwnerRows1405 I n) := by
  induction n with
  | zero => exact ‹Fintype I›
  | succ n ih =>
    letI : Fintype (paperOwnerRows1405 I n) := ih
    exact inferInstanceAs (Fintype (paperOwnerRows1405 I n ⊕ Unit))

instance paperOwnerRowsDecidableEq1405 {I : Type*} [DecidableEq I] (n : ℕ) :
    DecidableEq (paperOwnerRows1405 I n) := by
  induction n with
  | zero => exact ‹DecidableEq I›
  | succ n ih =>
    letI : DecidableEq (paperOwnerRows1405 I n) := ih
    exact inferInstanceAs (DecidableEq (paperOwnerRows1405 I n ⊕ Unit))

def paperOwnerTable1405
    {I Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (parent block : ∀ n, paperOwnerRows1405 I n)
    (A : ℕ → Module.End ℂ Y) :
    (n : ℕ) → paperOwnerRows1405 I n → Y →ₗ[ℂ] W
  | 0 => F
  | n+1 => Sum.elim (paperOwnerTable1405 F parent block A n)
      (fun _ => paperOwnerTable1405 F parent block A n (parent n) +
        (paperOwnerTable1405 F parent block A n (block n)).comp (A n))

def paperOwnerBank1405 (J : Type*) (d : ℕ) : ℕ → Type _
  | 0 => J
  | n+1 => paperOwnerBank1405 J d n ⊕ Fin d

/-- V24 §7.20, arbitrary-height physical row chain.  Every edge consumes
the accepted one-edge kernel basis theorem, with the same already
assembled table and the new actual difference map.  Each kernel basis
vector is literally a product. -/
theorem paper_actual_owner_chain1405
    {I J Y W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (parent block : ∀ n, paperOwnerRows1405 I n)
    (A : ℕ → Module.End ℂ Y)
    (n : ℕ) (hs : ∀ t < n, (A t).charpoly.Separable)
    (core : Basis J ℂ (LinearMap.ker (higherRowSum F)))
    (pure : ∀ j, ∃ (x : I → ℂ) (y : Y), (core j).val = thirdPureRow x y) :
    ∃ bank : Basis (paperOwnerBank1405 J (finrank ℂ Y) n) ℂ
        (LinearMap.ker (higherRowSum (paperOwnerTable1405 F parent block A n))),
      ∀ j, ∃ (x : paperOwnerRows1405 I n → ℂ) (y : Y), (bank j).val = thirdPureRow x y := by
  induction n with
  | zero => exact ⟨core,pure⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih (fun t ht => hs t (Nat.lt_trans ht (Nat.lt_succ_self n)))
    obtain ⟨N,_,hN⟩ := higher_actual_pure_core_append1159
      (paperOwnerTable1405 F parent block A n)
      (parent n) (block n) (A n) (hs n (Nat.lt_succ_self n)) M hM
    exact ⟨N,hN⟩

#print axioms paper_actual_owner_chain1405
end RectangularH3.LowDeficit
