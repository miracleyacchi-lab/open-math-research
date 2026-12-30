import FAR5ReducedCouplingV32039
import FAR5BandedStageAssemblyV32039
import Lean.Elab.Tactic.Omega

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section

/-- Literal original C++ block/scalar index. In a q×d shared owner grid,
block j occupies exactly column j*d+t, 0≤t<d. -/
def blockEncode (q d:ℕ) (x:Fin q×Fin d) : Fin (q*d) :=
  ⟨x.1.val*d+x.2.val,by
    have h1 : x.1.val*d+x.2.val < (x.1.val+1)*d := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_lt_add_left x.2.isLt _
    exact h1.trans_le (Nat.mul_le_mul_right d x.1.isLt)⟩

def blockDecode (q d:ℕ) (hd:0<d) (i:Fin (q*d)) : Fin q×Fin d :=
  (⟨i.val/d,(Nat.div_lt_iff_lt_mul hd).mpr i.isLt⟩,⟨i.val%d,Nat.mod_lt _ hd⟩)

def blockEquiv (q d:ℕ) (hd:0<d) : Fin q×Fin d≃Fin (q*d) where
  toFun := blockEncode q d
  invFun := blockDecode q d hd
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> apply Fin.ext
    · change (x.val*d+y.val)/d=x.val
      rw [Nat.mul_comm x.val d,Nat.mul_add_div hd,Nat.div_eq_of_lt y.isLt,add_zero]
    · change (x.val*d+y.val)%d=y.val
      rw [Nat.mul_comm x.val d,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt]
  right_inv := by
    intro i
    apply Fin.ext
    change i.val/d*d+i.val%d=i.val
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i.val d

variable {K : Type*} [Field K]
variable {k L q d : ℕ}

/-- Flatten the actual original block coupling at exactly its paper/C++
row and column index convention; no permutation may silently change
which owner coefficient is being tested. -/
def flatBlock (hL:0<L) (hd:0<d) (A:Matrix (Fin k×Fin L) (Fin q×Fin d) K) :
    Matrix (Fin (k*L)) (Fin (q*d)) K :=
  A.submatrix (blockEquiv k L hL).symm (blockEquiv q d hd).symm

theorem inj_of_flatBlock (hL:0<L) (hd:0<d) (A:Matrix (Fin k×Fin L) (Fin q×Fin d) K)
    (inj:Function.Injective (flatBlock hL hd A).mulVec) : Function.Injective A.mulVec := by
  intro x y h
  let E:=blockEquiv q d hd
  let R:=blockEquiv k L hL
  have eq (v:Fin q×Fin d→K) : (flatBlock hL hd A).mulVec (v∘E.symm)=(A.mulVec v)∘R.symm := by
    funext i
    change (∑j:Fin (q*d),A (R.symm i) (E.symm j)*v (E.symm j))=∑j:Fin q×Fin d,A (R.symm i) j*v j
    exact Equiv.sum_comp E.symm (fun j:Fin q×Fin d=>A (R.symm i) j*v j)
  have he : (flatBlock hL hd A).mulVec (x∘E.symm)=(flatBlock hL hd A).mulVec (y∘E.symm) := by rw [eq,eq,h]
  have he' := inj he
  funext j
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun he' (E j)

theorem blockInWindow (j:Fin q) (t:Fin d) (lo hi:ℕ) (hlo:lo≤j.val) (hhi:j.val<hi) :
    lo*d≤(blockEncode q d (j,t)).val ∧ (blockEncode q d (j,t)).val<hi*d := by
  change lo*d≤j.val*d+t.val ∧ j.val*d+t.val<hi*d
  constructor
  · exact (Nat.mul_le_mul_right d hlo).trans (Nat.le_add_right _ _)
  · have h1 : j.val*d+t.val<(j.val+1)*d := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_lt_add_left t.isLt _
    exact h1.trans_le (Nat.mul_le_mul_right d hhi)

variable {N : Type*} [Fintype N]
variable {E T : ℕ}
/-- Only the actual γ mask is needed for every outside-window zero in
banded certificate. Once a genuine shared-owner block lies outside
[l,u), its ENTIRE physical original row contribution is zero. -/
theorem reducedFlatOutside2039
    (F:Matrix N (Fin E) K) (B:Fin q→Matrix (Fin E) (Fin d) K)
    (A:Fin k→Matrix (Fin L) N K) (γ:Matrix (Fin k) (Fin q) K)
    (hL:0<L) (hd:0<d)
    (S:BandedStageData (K:=K) (m:=k*L) (n:=q*d) (T:=T))
    (rowBlock:Fin T→Fin k) (left right:Fin T→ℕ)
    (rowRead:∀s v,((blockEquiv k L hL).symm (S.original s v)).1=rowBlock s)
    (loRead:∀s,S.lo s=left s*d)
    (hiRead:∀s,S.lo s+S.len s=right s*d)
    (mask:∀s j,γ (rowBlock s) j≠0→left s≤j.val ∧ j.val<right s) :
    ∀s v z,z∉Set.range (S.window s)→flatBlock hL hd (reducedCoupling F B A γ) (S.original s v) z=0 := by
  intro s v z hz
  let j:=(blockEquiv q d hd).symm z
  let i:=(blockEquiv k L hL).symm (S.original s v)
  have he : γ i.1 j.1=0 := by
    by_contra nonzero
    have h := mask s j.1 (by rw [←rowRead s v];exact nonzero)
    have hw := blockInWindow j.1 j.2 (left s) (right s) h.1 h.2
    have ez : blockEncode q d j=z := (blockEquiv q d hd).apply_symm_apply z
    rw [ez,←loRead s,←hiRead s] at hw
    exact hz ((S.windowRead s z).mpr hw)
  change γ i.1 j.1*((A i.1*F)*B j.1) i.2 j.2=0
  rw [he,zero_mul]

#print axioms blockEquiv
#print axioms inj_of_flatBlock
#print axioms reducedFlatOutside2039
end
end FACombo.R5
