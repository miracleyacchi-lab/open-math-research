import PaperSmallSlotCurve65
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
open scoped BigOperators Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Wide29.Forest39.Raster
def alphaCoeff {R : Type*} [AddCommMonoid R] (f : Nat → R) (i : Fin 6) : R :=
  if i.val=0 then f 0+f 1
  else if i.val<5 then f (i.val+1)
  else ∑ k : Fin 5, f (k.val+1)
def liveX (v : Moves) (j : Fin 20) (r : Nat) : ℂ := coordX j r+dx (v j) r
noncomputable def arcX (w : Moves) (j : Fin 20) (r : Nat) : ℂ[X] :=
  Polynomial.C (coordX j r)+Polynomial.X*Polynomial.C (dx (w j) r)
theorem alphaCoeff_eval (f : Nat → ℂ[X]) (i : Fin 6) (t : ℂ) :
    (alphaCoeff f i).eval t=alphaCoeff (fun r => (f r).eval t) i := by
  unfold alphaCoeff
  split_ifs
  · exact Polynomial.eval_add
  · rfl
  · exact map_sum (Polynomial.evalRingHom t) _ _
theorem arcX_eval (w : Moves) (j : Fin 20) (r : Nat) (t : ℂ) :
    (arcX w j r).eval t=liveX (t • w) j r := by
  change (arcX w j r).eval t=coordX j r+dx (t • w j) r
  rw [dx_scale]
  simp [arcX]
  ring
theorem seed_alpha_nonzero (j : Fin 20) (i : Fin 6) : alphaCoeff (coordX j) i≠0 := by
  have hc := read coefficient_check j
  by_cases hz : i.val=0
  · rw [alphaCoeff,if_pos hz]
    have h : x (6+j.val) 0+x (6+j.val) 1≠0 := by
      intro h
      exact hc.2.2.1 (by simp [h])
    change (x (6+j.val) 0 : ℂ)+(x (6+j.val) 1 : ℂ)≠0
    simpa only [Nat.cast_add] using
      (Nat.cast_ne_zero.mpr h : ((x (6+j.val) 0+x (6+j.val) 1 : Nat) : ℂ)≠0)
  rw [alphaCoeff,if_neg hz]
  by_cases hi : i.val<5
  · rw [if_pos hi]
    let k : Fin 4 := ⟨i.val-1,by omega⟩
    have h : x (6+j.val) (2+k.val)≠0 := read hc.2.2.2.1 k
    have he : 2+k.val=i.val+1 := by dsimp [k];omega
    rw [he] at h
    exact Nat.cast_ne_zero.mpr h
  · rw [if_neg hi]
    have h : tally (fun k => x (6+j.val) (k+1)) 5≠0 := by
      intro h
      have hm : tally (fun k => x (6+j.val) (k+1)) 5 % 1009 ≠ 0 := hc.2.2.2.2
      exact hm (by rw [h])
    have ht := (Nat.cast_ne_zero.mpr h :
      (tally (fun k => x (6+j.val) (k+1)) 5 : ℂ)≠0)
    rw [tally_eq,Nat.cast_sum] at ht
    exact ht
noncomputable def coeffGuard (w : Moves) : ℂ[X] :=
  ∏ j : Fin 20, ∏ i : Fin 6, alphaCoeff (arcX w j) i
theorem coeffGuard_eval (w : Moves) (t : ℂ) :
    (coeffGuard w).eval t=∏ j : Fin 20, ∏ i : Fin 6, alphaCoeff (liveX (t • w) j) i := by
  change Polynomial.evalRingHom t (∏ j : Fin 20, ∏ i : Fin 6, alphaCoeff (arcX w j) i)=_
  simp only [map_prod,Polynomial.coe_evalRingHom,alphaCoeff_eval,arcX_eval]
theorem coeffGuard_origin (w : Moves) : (coeffGuard w).eval 0≠0 := by
  rw [coeffGuard_eval,zero_smul]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have he : liveX 0 j = coordX j := by
    funext r
    change coordX j r + dx (0 : SlotC) r = coordX j r
    simp [dx]
  rw [he]
  exact seed_alpha_nonzero j i
#print axioms coeffGuard_eval
#print axioms coeffGuard_origin
end RectangularH3.Paper.SmallSeam
