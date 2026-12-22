import HigherActualSpareCoreAppend1445Relink1328
import HigherActualOwnerIteration1312Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

universe u v w z t

def actualSpareRows (I : Type u) : ℕ → Type u
  | 0 => I
  | n+1 => actualSpareRows I n ⊕ Unit

instance actualSpareRowsFintype {I : Type u} [Fintype I] (n : ℕ) :
    Fintype (actualSpareRows I n) := by
  induction n with
  | zero => exact ‹Fintype I›
  | succ n ih =>
    letI : Fintype (actualSpareRows I n) := ih
    exact inferInstanceAs (Fintype (actualSpareRows I n ⊕ Unit))

instance actualSpareRowsDecidableEq {I : Type u} [DecidableEq I] (n : ℕ) :
    DecidableEq (actualSpareRows I n) := by
  induction n with
  | zero => exact ‹DecidableEq I›
  | succ n ih =>
    letI : DecidableEq (actualSpareRows I n) := ih
    exact inferInstanceAs (DecidableEq (actualSpareRows I n ⊕ Unit))

def actualSpareKeep {I : Type u} : (n : ℕ) → I → actualSpareRows I n
  | 0, i => i
  | n+1, i => .inl (actualSpareKeep n i)

def actualSpareLabel {I : Type u} : (n : ℕ) → Fin n → actualSpareRows I n
  | 0, i => i.elim0
  | n+1, i => if h : i.val < n then .inl (actualSpareLabel n ⟨i.val,h⟩) else .inr ()

@[simp] theorem actualSpareLabel_last {I : Type u} (n : ℕ) :
    actualSpareLabel (I:=I) (n+1) (Fin.last n) = .inr () := by
  change (if h : n < n then (Sum.inl (actualSpareLabel n ⟨n,h⟩) : actualSpareRows I n ⊕ Unit)
    else Sum.inr ()) = Sum.inr ()
  exact dif_neg (Nat.lt_irrefl n)

@[simp] theorem actualSpareLabel_castSucc {I : Type u} (n : ℕ) (j : Fin n) :
    actualSpareLabel (I:=I) (n+1) j.castSucc = .inl (actualSpareLabel n j) := by
  change (if h : j.val < n then (Sum.inl (actualSpareLabel n ⟨j.val,h⟩) :
    actualSpareRows I n ⊕ Unit) else Sum.inr ()) = Sum.inl (actualSpareLabel n j)
  exact dif_pos j.isLt

/-- Add the actual spare rows in order. Each slot is indexed by its
source row's own slot type and retains its original owner and vector.
The resulting bank is the complete pure horizontal kernel of one
ordinary row sum on the original common quotient. -/
theorem higher_actual_all_spare_core1522
    {I : Type u} {J : Type (max v z)} {Y : Type z} {W : Type t}
    [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (F : I → Y →ₗ[ℂ] W) (S : ℕ → Type v)
    (owner : ∀ n, S n → I) (vec : ∀ n, S n → Y)
    (n : ℕ) (hv : ∀ i < n, LinearIndependent ℂ (vec i)) (scale : ℂ)
    (core : Basis J ℂ (LinearMap.ker (higherRowSum F)))
    (hpure : ∀ j, ∃ (x : I → ℂ) (y : Y), (core j).val = thirdPureRow x y) :
    ∃ G : actualSpareRows I n → Y →ₗ[ℂ] W,
      (∀ i, G (actualSpareKeep n i) = F i) ∧
      (∀ (i : Fin n) (j : S i.val),
        G (actualSpareLabel n i) (vec i.val j) =
          scale • F (owner i.val j) (vec i.val j)) ∧
      ∃ (K : Type (max v z)) (B : Basis K ℂ (LinearMap.ker (higherRowSum G))),
        ∀ j, ∃ (x : actualSpareRows I n → ℂ) (y : Y), (B j).val = thirdPureRow x y := by
  induction n with
  | zero =>
    exact ⟨F,fun _ => rfl,fun i => i.elim0,J,core,hpure⟩
  | succ n ih =>
    obtain ⟨G,hG,hslots,K,B,hB⟩ := ih (fun i hi => hv i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    obtain ⟨g,hg,A,hA⟩ := higher_actual_spare_core_append1445 G
      (actualSpareKeep n ∘ owner n) (vec n) (hv n (Nat.lt_succ_self n)) scale B hB
    refine ⟨Sum.elim G (fun _ : Unit => g), hG,?_,_,A,hA⟩
    intro i
    induction i using Fin.lastCases with
    | last =>
      intro j
      rw [actualSpareLabel_last]
      change g (vec n j) = scale • F (owner n j) (vec n j)
      simpa only [Function.comp_apply,hG] using hg j
    | cast j =>
      intro s
      rw [actualSpareLabel_castSucc]
      exact hslots j s

#print axioms higher_actual_all_spare_core1522
end RectangularH3.LowDeficit
