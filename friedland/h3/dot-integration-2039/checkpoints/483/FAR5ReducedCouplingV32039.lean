import Mathlib.LinearAlgebra.Matrix.ToLin

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {N E D L Q P : Type*} [Fintype N] [Fintype E] [Fintype D] [Fintype L] [Fintype Q] [Fintype P]

/-- Literal reduced coupled equations on the shared actual radial
coordinates F, each shared owner's actual arm-kernel coordinates B,
and dedicated owner's true selected arm rows A. Coefficient γ is the
same original systematic Gale row, not an independent rank witness. -/
def reducedCoupling (F:Matrix N E K) (B:Q→Matrix E D K) (A:P→Matrix L N K)
    (γ:Matrix P Q K) : Matrix (P×L) (Q×D) K :=
  fun i j=>γ i.1 j.1*((A i.1*F)*B j.1) i.2 j.2

/- Exact original coupled arm equations after the actual kernel charts.
This is valid for a containing chart of a kernel as well as a basis of
it: no unused radial/arm equation needs to be checked on chart columns. -/
omit [Fintype L] [Fintype P] in
theorem reducedCoupling_read (F:Matrix N E K) (B:Q→Matrix E D K) (A:P→Matrix L N K)
    (γ:Matrix P Q K) (z:Q→D→K) (i:P×L) :
    (reducedCoupling F B A γ).mulVec (fun j=>z j.1 j.2) i=
      (A i.1).mulVec (∑j:Q,γ i.1 j • (F*B j).mulVec (z j)) i.2 := by
  classical
  have lin : (A i.1).mulVec (∑j:Q,γ i.1 j • (F*B j).mulVec (z j)) =
      ∑j:Q,γ i.1 j • (A i.1).mulVec ((F*B j).mulVec (z j)) := by
    change (A i.1).mulVecLin (∑j:Q,γ i.1 j • (F*B j).mulVec (z j)) =
      ∑j:Q,γ i.1 j • (A i.1).mulVecLin ((F*B j).mulVec (z j))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact map_smul _ _ _
  rw [lin]
  change (∑j:Q×D,γ i.1 j.1*((A i.1*F)*B j.1) i.2 j.2*z j.1 j.2)=_
  rw [Fintype.sum_prod_type,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change (∑v:D,γ i.1 j*((A i.1*F)*B j) i.2 v*z j v)=
    γ i.1 j * (A i.1).mulVec ((F*B j).mulVec (z j)) i.2
  rw [Matrix.mulVec_mulVec,←Matrix.mul_assoc]
  change (∑v:D,γ i.1 j*((A i.1*F)*B j) i.2 v*z j v)=
    γ i.1 j *∑v:D,((A i.1*F)*B j) i.2 v*z j v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

/- Actual reduced injectivity implies the original unknown shared
matrices are zero. No rank on separate artificial per-owner quotients
is used: all F/B/A entries refer to the same mark configuration. -/
omit [Fintype L] [Fintype P] in
theorem reducedCoupling_zero (F:Matrix N E K) (B:Q→Matrix E D K) (A:P→Matrix L N K)
    (γ:Matrix P Q K) (f:Q→N→K)
    (charts:∀j,∃z:D→K,(F*B j).mulVec z=f j)
    (arms:∀i,(A i).mulVec (∑j:Q,γ i j • f j)=0)
    (inj:Function.Injective (reducedCoupling F B A γ).mulVec) : ∀j,f j=0 := by
  classical
  choose z hz using charts
  have hzero : (reducedCoupling F B A γ).mulVec (fun j=>z j.1 j.2)=0 := by
    funext i
    rw [reducedCoupling_read F B A γ z i]
    simp only [hz]
    exact congrFun (arms i.1) i.2
  have hzflat : (fun j:Q×D=>z j.1 j.2)=0 := inj (hzero.trans (Matrix.mulVec_zero _).symm)
  intro j
  have he : z j=0 := by
    funext v
    exact congrFun hzflat (j,v)
  rw [←hz j,he,Matrix.mulVec_zero]

variable {R S : Type*} [Fintype R] [Fintype S] [DecidableEq S]
/- A left inverse of a square of actual selected rows certifies
injectivity of the literal rectangular original coupling. -/
omit [Fintype R] in
theorem injective_of_selected_left_inverse (M:Matrix R S K) (e:S↪R)
    (C:Matrix S S K) (h:C*(M.submatrix e id)=1) : Function.Injective M.mulVec := by
  intro x y eq
  have hs : (M.submatrix e id).mulVec x=(M.submatrix e id).mulVec y := by
    funext i
    exact congrFun eq (e i)
  have he := congrArg C.mulVec hs
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h,Matrix.one_mulVec,Matrix.one_mulVec] at he
  exact he

#print axioms reducedCoupling_read
#print axioms reducedCoupling_zero
#print axioms injective_of_selected_left_inverse
end
end FACombo.R5
