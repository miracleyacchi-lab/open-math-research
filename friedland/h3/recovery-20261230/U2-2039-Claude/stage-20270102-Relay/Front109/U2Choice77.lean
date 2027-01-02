import U2Restore77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 36000
variable {m p : ℕ}

structure Slope54 (m : ℕ) where
  p : ℕ
  star : Bool
  s : C m
  x : ℂ
  y : ℂ
  sl : Slopes s x y

namespace Slope54
variable (S : Slope54 m)

/-- One scalar suffices for all collisions in all groups. -/
def vary (z : Unit → ℂ) (j : Fin m) :=
  if j.val<S.p then S.s j
  else if S.star=true ∧ j.val=S.p then S.y else S.x+z ()*(S.s j-S.x)

theorem base (z : Unit → ℂ) (i : Fin m) (h : i.val<S.p) : S.vary z i = S.s i := by
  simp [vary,h]

theorem marked (z : Unit → ℂ) (u : Fin m) (hu : S.star=true ∧ u.val=S.p) : S.vary z u=S.y := by
  simp [vary,hu.1,hu.2]

theorem sep (w : C m) (hw : Supp S.p w) (u : Fin m) (i : Fin m) (iu : i≠u) (wi : w i≠0) :
    S.vary 0 i ≠ S.vary 0 u := by
  have small : i.val<S.p := by by_contra! e;exact wi (hw _ e)
  rw [S.base 0 i small]
  by_cases e : u.val<S.p
  · rw [S.base 0 u e]
    exact fun h => iu (S.sl.1 h)
  simp only [vary,e,ite_false,Pi.zero_apply,zero_mul,add_zero]
  split
  · exact S.sl.2.2.1 i
  exact S.sl.2.1 i

theorem reg (i : Fin m) : RatioAt 0 (fun z => S.vary z i) := by
  unfold vary
  split
  · exact RatioAt.const _
  split
  · exact RatioAt.const _
  exact (RatioAt.const _).add ((RatioAt.coord ()).mul (RatioAt.const _))

theorem distinct : Often fun z => Function.Injective (S.vary z) := by
  let P : Fin m → MvPolynomial Unit ℂ := fun j =>
    if j.val<S.p then MvPolynomial.C (S.s j)
    else if S.star=true ∧ j.val=S.p then MvPolynomial.C S.y
    else MvPolynomial.C S.x+MvPolynomial.X ()*MvPolynomial.C (S.s j-S.x)
  have ev (z : Unit → ℂ) : (fun i => MvPolynomial.eval z (P i))=S.vary z := by
    funext i
    unfold vary P
    split_ifs <;> simp
  have form (i : Fin m) : S.vary 1 i=if S.star=true ∧ i.val=S.p then S.y else S.s i := by
    by_cases hi : i.val<S.p
    · simp [vary,hi,ne_of_lt hi]
    simp [vary,hi]
  suffices h : Function.Injective (S.vary 1) by
    have r := Often.injective P ⟨1, by rw [ev];exact h⟩
    exact r.mono fun z hz => by rw [ev] at hz;exact hz
  intro i j h
  rw [form,form] at h
  split_ifs at h with a b b
  · exact Fin.ext (a.2.trans b.2.symm)
  · exact (S.sl.2.2.1 j h.symm).elim
  · exact (S.sl.2.2.1 i h).elim
  exact S.sl.1 h

end Slope54

theorem send54 {Y T : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
    (F : Y →ₗ[ℂ] T) (Φ : C m →ₗ[ℂ] Y) (s v w : C m) (u : Fin m) :
    eval54 (F.comp Φ) s v w u=F (eval54 Φ s v w u) := by
  rw [eval54_diag,eval54_diag];rfl

#print axioms Slope54.distinct
#print axioms Slope54.sep
#print axioms send54
end
end RectangularH3.U2Jan.High77
