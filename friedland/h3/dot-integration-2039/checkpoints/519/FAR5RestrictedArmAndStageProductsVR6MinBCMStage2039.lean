import FAR5DedicatedRowMiR6MinBCM2039
import FAR5LiteralBlockIndicesV2R6Stage2039

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {a b r n0 W0 out E : ℕ}
variable {X:Fin r→Fin a→K} {Y:Fin r→Fin b→K}
namespace RestrictedRadialChart
variable (C : RestrictedRadialChart (n0:=n0) (W0:=W0) (out:=out) (e:=E) X Y)

/-- Since the *actual* common radial chart is zero on excluded cells,
owner arm products can be checked using only W0 selected coordinate
columns. Every stored field row is still an original physical arm. -/
theorem armProjectedRestrict (t:Fin r) : armRows X Y t*C.F =
    ((armRows X Y t).submatrix id (fun i=>C.cellSplit (.inl i)))*C.W := by
  classical
  ext i j
  change (∑n:Cell a b,armRows X Y t i n*C.F n j)=
    ∑u:Fin W0,armRows X Y t i (C.cellSplit (.inl u))*C.W u j
  have he:=Equiv.sum_comp C.cellSplit (fun n=>armRows X Y t i n*C.F n j)
  rw [Fintype.sum_sum_type] at he
  rw [←he]
  have hL : (∑u:Fin W0,armRows X Y t i (C.cellSplit (.inl u))*C.F (C.cellSplit (.inl u)) j)=
      ∑u:Fin W0,armRows X Y t i (C.cellSplit (.inl u))*C.W u j := by
    apply Finset.sum_congr rfl
    intro u _
    simp [F]
  have hR : (∑u:Fin out,armRows X Y t i (C.cellSplit (.inr u))*C.F (C.cellSplit (.inr u)) j)=0 := by
    apply Finset.sum_eq_zero
    intro u _
    simp [F]
  rw [hL,hR,add_zero]

variable {L : ℕ}
/-- Selected actual arm rows, same restricted radial product. -/
theorem selectedArmProjected (t:Fin r) (sel:Fin L↪Arm a b) :
    ((armRows X Y t).submatrix sel id)*C.F =
      ((armRows X Y t).submatrix sel (fun i=>C.cellSplit (.inl i)))*C.W := by
  ext i j
  exact congrFun (congrFun (C.armProjectedRestrict t) (sel i)) j

end RestrictedRadialChart

variable {N : Type*} [Fintype N]
variable {q k d L : ℕ}
variable (F : Matrix N (Fin E) K) (B : Fin q→Matrix (Fin E) (Fin d) K)
variable (A : Fin k→Matrix (Fin L) N K) (γ:Matrix (Fin k) (Fin q) K)

/-- One true band's local shared-column readout. This is literally the
original Γ-weighted B_j blocks in the original column order. -/
def stageColumns (i:Fin k) (lo hi:ℕ) (h:hi≤q) : Matrix (Fin E) (Fin (hi-lo)×Fin d) K :=
  fun t j=>
    let bidx : Fin q := ⟨lo+j.1.val,by have hj:=j.1.isLt;omega⟩
    γ i bidx*B bidx t j.2

/-- All actual C rows of one original band can be verified by ONE
rectangular product of the actual dedicated reduced A·F and the true
weighted B columns. This avoids separately checking every shared block
product and does not change any original scalar coefficients. -/
theorem stageProduct_read (i:Fin k) (lo hi:ℕ) (h:hi≤q) (u:Fin L) (v:Fin (hi-lo)×Fin d) :
    ((A i*F)*stageColumns B γ i lo hi h) u v =
      reducedCoupling F B A γ (i,u) (⟨lo+v.1.val,by have hv:=v.1.isLt;omega⟩,v.2) := by
  classical
  let j : Fin q := ⟨lo+v.1.val,by have hv:=v.1.isLt;omega⟩
  change (∑t:Fin E,(A i*F) u t*(γ i j*B j t v.2))=γ i j*∑t:Fin E,(A i*F) u t*B j t v.2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Actual global block offset is exactly the local stage column offset
plus lo*d. This is the old half-open window, not arbitrary row/col
permutation. -/
theorem bandColumnOffset (lo hi:ℕ) (h:hi≤q) (hd:0<d) (z:Fin ((hi-lo)*d)) :
    (blockEncode q d (⟨lo+((blockEquiv (hi-lo) d hd).symm z).1.val,by
      have hz:=((blockEquiv (hi-lo) d hd).symm z).1.isLt;omega⟩,
      ((blockEquiv (hi-lo) d hd).symm z).2)).val=lo*d+z.val := by
  let v:=(blockEquiv (hi-lo) d hd).symm z
  have he : (blockEncode (hi-lo) d v).val=z.val := congrArg Fin.val ((blockEquiv (hi-lo) d hd).apply_symm_apply z)
  change (lo+v.1.val)*d+v.2.val=lo*d+z.val
  change v.1.val*d+v.2.val=z.val at he
  rw [Nat.add_mul,←Nat.add_assoc,he]

#print axioms RestrictedRadialChart.armProjectedRestrict
#print axioms RestrictedRadialChart.selectedArmProjected
#print axioms stageProduct_read
#print axioms bandColumnOffset
end
end FACombo.R5
