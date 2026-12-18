import CoreFanCompletedRecord198
import CoreFanOldProductLift198
import CoreFanScalarCoordinates199

/-! The full kernel is spanned by actual pair products, gives a nonzero
guard in the original scalar coordinates, and contains the fixed
marked coordinate pairs. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module

theorem coreFan_literal_record199 {p s k T h B E : ℕ} {Q : Type*} {H : Type}
    [Fintype Q] [DecidableEq Q] [Fintype H]
    (mark : Fin k ↪ Fin p) (hT : k≤T)
    (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (M : Fin p → Matrix Q (Fin B) ℂ) (core : Fin h ↪ Fin p)
    (onto : Function.Surjective
      (Matrix.mulVec (Matrix.of (fun j (v : Fin h × Fin B) => M (core v.1) j v.2))))
    (guard : MvPolynomial (ScalarGuardIndex199 mark s Q) ℂ) (hg : guard ≠ 0)
    (oldX : H → Fin p → ℂ) (oldY : H → Fin B → ℂ)
    (oldind : LinearIndependent ℂ (fun i => productVector196 (oldX i) (oldY i)))
    (oldKer : ∀ i, coreBlockMap196 (fun j => (M j).mulVecLin)
      (productVector196 (oldX i) (oldY i)) = 0)
    (hcount : Fintype.card H=p*B-E) (hQ : Fintype.card Q=E) (hE : E≤p*B) :
    ∃ (S : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
      (L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ))
      (J : Type) (_ : Fintype J)
      (X : J → Fin p ⊕ Fin s → ℂ) (Y : J → Fin k ⊕ Fin B → ℂ),
      let A := fullCoreMap196 L (Sum.elim (fun j => (M j).mulVecLin) S)
      let v := fun i => productVector196 (X i) (Y i)
      eval (literalScalarValue199 (mark:=mark) L) guard ≠ 0 ∧
      (∀ l, ∃ j, X j = Pi.single (.inl (mark l)) 1 ∧
        Y j = Sum.elim (Pi.single l 1) 0) ∧
      LinearIndependent ℂ v ∧ Submodule.span ℂ (Set.range v) = LinearMap.ker A := by
  classical
  let v0 := fun i => productVector196 (oldX i) (oldY i)
  let old := fun i => oldCoreExtend198 (S:=Fin s) (V:=Fin k) (v0 i)
  obtain ⟨hoi,hos,hop,hok⟩ := oldCoreExtend_record198 (S:=Fin s) (V:=Fin k)
    (fun j => (M j).mulVecLin) v0 oldind oldKer
  let guard' := bind₁ (scalarCoordinateSubst199 extra (-1)) guard
  obtain ⟨lam,y,S,L,J,C,fst,shift,_,hguard,hL,hshift,hi,he⟩ :=
    coreFan_completed_record198 mark hT cap extra M core onto guard'
      (scalar_unShear_guard_nonzero199 extra guard hg) old hoi hos hop hok hcount hQ hE
  let localFinite (j : Fin s) : Finite (J j) := Module.Finite.finite_basis (C j)
  let localFintype (j : Fin s) : Fintype (J j) := Fintype.ofFinite (J j)
  let I := ScalarCell192 p s k ⊕ ((Σ j, J j) ⊕ H)
  let X : I → Fin p ⊕ Fin s → ℂ := Sum.elim (scalarFirst197 mark extra)
    (Sum.elim (fun j => fst j.1 j.2) (fun i => Sum.elim (oldX i) (fun _ => 0)))
  let Y : I → Fin k ⊕ Fin B → ℂ := Sum.elim (fun q => Sum.elim (Pi.single q.2 1) (shift q))
    (Sum.elim (fun j => Sum.elim 0 (C j.1 j.2)) (fun i => Sum.elim 0 (oldY i)))
  let owner : Fin s ↪ Fin p ⊕ Fin s := ⟨Sum.inr,Sum.inr_injective⟩
  have hv : (fun i => productVector196 (X i) (Y i)) =
      Sum.elim (scalarLift197 mark extra shift)
        (Sum.elim (spareProduct197 (V:=Fin k) owner fst C) old) := by
    funext i
    rcases i with i | j | h
    · rfl
    · rfl
    · exact (oldCoreExtend_product198 (oldX h) (oldY h)).symm
  refine ⟨S,L,I,inferInstance,X,Y,?_,?_,?_,?_⟩
  · rw [← scalar_unShear_guard_eval199 extra L guard]
    simpa only [guard',hL] using hguard
  · intro l
    refine ⟨(Sum.inl (Sum.inl (mark l),l) : I),?_,?_⟩
    · simp [X,scalarFirst197]
    · simp [Y,hshift]
  · rw [hv]
    exact hi
  · rw [hv]
    exact he

#print axioms coreFan_literal_record199
end RectangularH3.FortyEight.SmallWide
