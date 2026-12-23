import DualMaskedPeriodCommon1140
import Mathlib.Algebra.Group.Fin.Basic
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace RectangularH3.MaskedPeriod1140
open scoped BigOperators

theorem move_dual_masked_period1140 {a b c r : Nat}
    (S T S' T' : Finset (Fin r)) (π : Equiv.Perm (Fin r))
    (hS : ∀ p,p∈S'↔π p∈S) (hT : ∀ p,p∈T'↔π p∈T)
    (hw : ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ, ∃ z : Fin r→Fin c→ℂ,
      Function.Surjective (tangentMatrix x (liftMask T y) (liftMask S z)).mulVec) :
    ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ, ∃ z : Fin r→Fin c→ℂ,
      Function.Surjective (tangentMatrix x (liftMask T' y) (liftMask S' z)).mulVec := by
  classical
  obtain ⟨x,y,z,hw⟩ := hw
  refine ⟨fun p=>x (π p),fun p=>y (π p),fun p=>z (π p),?_⟩
  intro V
  obtain ⟨q,hq⟩ := hw V
  refine ⟨fun (p,s)=>q (π p,s),?_⟩
  funext ⟨i,j,k⟩
  rw [tangentMatrix_action]
  have h := congrFun hq (i,j,k)
  rw [tangentMatrix_action] at h
  rw [←h]
  simp only [liftMask,hS,hT]
  exact Equiv.sum_comp π (fun p : Fin r =>
    q (p,.inl i)*(liftMask T y p j * liftMask S z p k) +
    x p i*(q (p,.inr (.inl j))*liftMask S z p k) +
    x p i*(liftMask T y p j*q (p,.inr (.inr k))))

#print axioms move_dual_masked_period1140
end RectangularH3.MaskedPeriod1140

namespace RectangularH3.FiveM18Plan1140
open MaskedPeriod1140
abbrev R := Fin 93
abbrev B := Fin 3
abbrev C := Fin 11
def er : R ≃ B × Fin 31 := (finProdFinEquiv : Fin 3 × Fin 31 ≃ Fin (3*31)).symm
def lb (p : R) : B := (er p).1
def lc (p : R) : C := ⟨(er p).2.val/3,by have := (er p).2.isLt; omega⟩
def width (_ : B) : Nat := 12
def depth (t : C) : Nat := if t.val=10 then 1 else 4
def Bs : Finset R := Finset.univ.filter (fun p=>lb p=0)
def Cs (len : Nat) : Finset R := Finset.univ.filter (fun p=>(er p).2.val<len)
def offset (t : C) : Fin 31 := ⟨3*t.val,by have:=t.isLt;omega⟩
def rotate {n : Nat} [NeZero n] (i : Fin n) : Equiv.Perm (Fin n) where
  toFun p := p-i
  invFun p := p+i
  left_inv p := sub_add_cancel p i
  right_inv p := add_sub_cancel_right p i
def perm (s : B) (t : C) : Equiv.Perm R :=
  er.trans ((Equiv.prodCongr (rotate s) (rotate (offset t))).trans er.symm)
theorem maskB (s : B) (t : C) (p : R) :
    p∈dualLabels lb s ↔ perm s t p∈Bs := by
  simp only [dualLabels,Bs,Finset.mem_filter,Finset.mem_univ,true_and]
  revert s t p
  decide +kernel
theorem maskC (s : B) (t : C) (p : R) :
    p∈dualLabels lc t ↔ perm s t p∈Cs (if t.val=10 then 1 else 3) := by
  simp only [dualLabels,Cs,Finset.mem_filter,Finset.mem_univ,true_and]
  revert s t p
  decide +kernel
/-- Only two physical matrix types remain in the symmetric 3×11 table.
The witness for each type is still a literal local full-row-rank test. -/
theorem grid_of_two_masks1140
    (h4 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 12→ℂ, ∃ z : R→Fin 4→ℂ,
      Function.Surjective (tangentMatrix x (liftMask Bs y) (liftMask (Cs 3) z)).mulVec)
    (h1 : ∃ x : R→Fin 5→ℂ, ∃ y : R→Fin 12→ℂ, ∃ z : R→Fin 1→ℂ,
      Function.Surjective (tangentMatrix x (liftMask Bs y) (liftMask (Cs 1) z)).mulVec) :
    GridSpan 5 36 41 93 := by
  let eb : (Σ s : B,Fin (width s)) ≃ Fin 36 := Fintype.equivOfCardEq (by decide +kernel)
  let ec : (Σ t : C,Fin (depth t)) ≃ Fin 41 := Fintype.equivOfCardEq (by decide +kernel)
  apply grid_of_dual_masked_period1140 width depth eb ec lb lc
  intro s t
  by_cases ht : t.val=10
  · have hd : depth t=1 := if_pos ht
    rw [hd]
    exact move_dual_masked_period1140 (Cs 1) Bs (dualLabels lc t) (dualLabels lb s) (perm s t)
        (fun p=>by simpa only [if_pos ht] using maskC s t p) (maskB s t) h1
  · have hd : depth t=4 := if_neg ht
    rw [hd]
    exact move_dual_masked_period1140 (Cs 3) Bs (dualLabels lc t) (dualLabels lb s) (perm s t)
        (fun p=>by simpa only [if_neg ht] using maskC s t p) (maskB s t) h4

#print axioms maskB
#print axioms maskC
#print axioms grid_of_two_masks1140
end RectangularH3.FiveM18Plan1140
