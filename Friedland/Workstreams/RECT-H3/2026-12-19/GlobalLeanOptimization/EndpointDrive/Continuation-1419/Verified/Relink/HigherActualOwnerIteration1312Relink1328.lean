import HigherActualTwoEdgeAppend1248Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

def higherOwnerRows (I : Type*) : ℕ → Type _
  | 0 => I
  | n+1 => (higherOwnerRows I n ⊕ Unit) ⊕ Unit

instance higherOwnerRowsFintype {I : Type*} [Fintype I] (n : ℕ) :
    Fintype (higherOwnerRows I n) := by
  induction n with
  | zero => exact ‹Fintype I›
  | succ n ih =>
    letI : Fintype (higherOwnerRows I n) := ih
    exact inferInstanceAs (Fintype ((higherOwnerRows I n ⊕ Unit) ⊕ Unit))

instance higherOwnerRowsDecidableEq {I : Type*} [DecidableEq I] (n : ℕ) :
    DecidableEq (higherOwnerRows I n) := by
  induction n with
  | zero => exact ‹DecidableEq I›
  | succ n ih =>
    letI : DecidableEq (higherOwnerRows I n) := ih
    exact inferInstanceAs (DecidableEq ((higherOwnerRows I n ⊕ Unit) ⊕ Unit))

def higherOwnerKeep {I : Type*} : (n : ℕ) → I → higherOwnerRows I n
  | 0, i => i
  | n+1, i => .inl (.inl (higherOwnerKeep n i))

def higherOwnerTable
    {I Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (root left right : I) (A B : ℕ → Module.End ℂ Y) :
    (n : ℕ) → higherOwnerRows I n → Y →ₗ[ℂ] W
  | 0 => F
  | n+1 => Sum.elim
      (Sum.elim (higherOwnerTable F root left right A B n)
        (fun _ => F root + (F left).comp (A n)))
      (fun _ => F root + (F left).comp (A n) + (F right).comp (B n))

theorem higher_owner_table_keeps1312
    {I Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (root left right : I) (A B : ℕ → Module.End ℂ Y)
    (n : ℕ) (i : I) :
    higherOwnerTable F root left right A B n (higherOwnerKeep n i) = F i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def higherOwnerBank (J : Type*) (d : ℕ) : ℕ → Type _
  | 0 => J
  | n+1 => (higherOwnerBank J d n ⊕ Fin d) ⊕ Fin d

/-- All actual two-edge owners in a prescribed order, without resampling
the physical root or either private owner map between edges. -/
theorem higher_actual_owner_iteration1312
    {I J Y W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (root left right : I) (A B : ℕ → Module.End ℂ Y)
    (n : ℕ) (hs : ∀ t < n, (A t).charpoly.Separable ∧ (B t).charpoly.Separable)
    (core : Basis J ℂ (LinearMap.ker (higherRowSum F)))
    (pure : ∀ j, ∃ (x : I → ℂ) (y : Y), (core j).val = thirdPureRow x y) :
    ∃ bank : Basis (higherOwnerBank J (finrank ℂ Y) n) ℂ
        (LinearMap.ker (higherRowSum (higherOwnerTable F root left right A B n))),
      ∀ j, ∃ (x : higherOwnerRows I n → ℂ) (y : Y), (bank j).val = thirdPureRow x y := by
  induction n with
  | zero => exact ⟨core,pure⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih (fun t ht => hs t (Nat.lt_trans ht (Nat.lt_succ_self n)))
    let G := higherOwnerTable F root left right A B n
    have hOut := higher_actual_two_edge_append1248
      (higherOwnerTable F root left right A B n)
      (higherOwnerKeep n root) (higherOwnerKeep n left) (higherOwnerKeep n right)
      (A n) (B n) (hs n (Nat.lt_succ_self n)).1 (hs n (Nat.lt_succ_self n)).2 M hM
    let T : higherOwnerRows I (n+1) → Y →ₗ[ℂ] W :=
      Sum.elim (Sum.elim G (fun _ : Unit =>
        G (higherOwnerKeep n root) + (G (higherOwnerKeep n left)).comp (A n)))
        (fun _ : Unit => G (higherOwnerKeep n root) + (G (higherOwnerKeep n left)).comp (A n) +
          (G (higherOwnerKeep n right)).comp (B n))
    obtain ⟨N,_,hN⟩ := hOut
    have hpure : ∃ bank : Basis (higherOwnerBank J (finrank ℂ Y) (n+1)) ℂ
        (LinearMap.ker (higherRowSum T)),
        ∀ j, ∃ (x : higherOwnerRows I (n+1) → ℂ) (y : Y),
          (bank j).val = thirdPureRow x y := ⟨N,hN⟩
    have he : T = higherOwnerTable F root left right A B (n+1) := by
      change Sum.elim (Sum.elim G (fun _ : Unit =>
          G (higherOwnerKeep n root) + (G (higherOwnerKeep n left)).comp (A n)))
          (fun _ : Unit => G (higherOwnerKeep n root) + (G (higherOwnerKeep n left)).comp (A n) +
            (G (higherOwnerKeep n right)).comp (B n)) = _
      rw [show G (higherOwnerKeep n root) = F root from higher_owner_table_keeps1312 _ _ _ _ _ _ _ _,
        show G (higherOwnerKeep n left) = F left from higher_owner_table_keeps1312 _ _ _ _ _ _ _ _,
        show G (higherOwnerKeep n right) = F right from higher_owner_table_keeps1312 _ _ _ _ _ _ _ _]; rfl
    exact he ▸ hpure

#print axioms higher_actual_owner_iteration1312
end RectangularH3.LowDeficit
