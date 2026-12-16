import MatchingLowerRaw
import MatchingTiltedCoordinates

namespace RectangularH3.Boundary.Matching
open RectangularH3.MatchingCaseThree MvPolynomial
noncomputable section

variable {a b c r t q n : ℕ}
variable {D M H J : Type*}

def offProjectLinear (j₀ : J) (j : Fin n) (y : Middle ℂ (Fin n) D M H J) :
    Middle ℂ (Fin n) D M H J →ₗ[ℂ] (D → ℂ) where
  toFun := offProject j₀ j y
  map_add' := by intro v w; funext i; simp [offProject]; ring
  map_smul' := by intro s v; funext i; simp [offProject]; ring

/-- In real lower rows, the tilted private directions and the matched
donor radial column vanish under the typed projection. The left over
form is the same shared donor vector for *every* lower block. -/
theorem lower_tilted (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (v : PrimalCol a b r t q n → ℂ) (u : Fin t) (j : Fin n)
    (T : (Fin a → ℂ) →ₗ[ℂ] Middle ℂ (Fin n) D M H J) (j₀ : J)
    (h : ∀ l : Fin t, offPrivate j₀ j (T (leftRaw p (Q (E.edge (e j) ((E.edge m).symm g),l)))))
    (hy : donor (T (leftRaw p (Q ((E.edge m).symm g,u)))))
    (hy₁ : (T (leftRaw p (Q ((E.edge m).symm g,u)))).1=1) :
    let G := (E.edge m).symm g
    let y := T (leftRaw p (Q (G,u)))
    offProjectLinear j₀ j y
        (T (fun i => ((primalMatrix E Q e m g).map (eval p)).mulVec v (.inr (u,j,i)))) =
      offProjectLinear j₀ j y
        (T (∑ l : Fin t, v (.inr (u,.inl l)) • leftRaw p (Q (G,l)))) := by
  dsimp only
  let G := (E.edge m).symm g
  let Y := leftRaw p (Q (G,u))
  let y := T Y
  let F := (offProjectLinear j₀ j y).comp T
  have hvect :
      (fun i => ((primalMatrix E Q e m g).map (eval p)).mulVec v (.inr (u,j,i))) =
      (∑ l : Fin t, v (.inr (u,.inl l)) • leftRaw p (Q (G,l))) +
      ((∑ l : Fin t, v (.inr (u,.inr (e j,.inl l))) • leftRaw p (Q (E.edge (e j) G,l))) +
        v (.inr (u,.inr (e j,.inr ()))) • Y) := by
    funext i
    rw [lower_raw]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm,Y,G]
  change F _ = F _
  rw [hvect,map_add,map_add,map_sum,map_smul]
  have hPrivate (l : Fin t) : F (leftRaw p (Q (E.edge (e j) G,l)))=0 := by
    funext i
    exact (offProject_ker j₀ j y _ hy hy₁).mpr
      ⟨T (leftRaw p (Q (E.edge (e j) G,l))),h l,0,by simp⟩ i
  have hRadial : F Y=0 := by
    funext i
    exact (offProject_ker j₀ j y y hy hy₁).mpr
      ⟨0,⟨by simp,fun _ => rfl⟩,1,by simp⟩ i
  simp only [map_sum,map_smul,hPrivate,hRadial,smul_zero,Finset.sum_const_zero,add_zero]

#print axioms lower_tilted
end
end RectangularH3.Boundary.Matching
