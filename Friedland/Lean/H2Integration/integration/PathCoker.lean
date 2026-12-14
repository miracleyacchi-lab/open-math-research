import CorePath
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching CanonicalMatrix PathDimensions Module LinearMap Finset
noncomputable section
set_option maxHeartbeats 1500000

def allDiag (l s : ℕ) : (Out l s → ℂ) →ₗ[ℂ] (Fin (l-s) → ℂ) :=
  LinearMap.pi fun j => readDiag l s (s+j.val)

def firstColumn (l s : ℕ) (z : Fin (l-s) → ℂ) (q : Out l s) :=
  if h : s ≤ q.1.val ∧ q.2.val=0 then
    (-1:ℂ)^q.1.val * z ⟨q.1.val-s,by omega⟩ else 0

theorem diag_right_inverse (l s : ℕ) (z : Fin (l-s) → ℂ) :
    allDiag l s (firstColumn l s z)=z := by
  funext j
  let d := s+j.val
  have hd : d < l := by unfold d; omega
  have hs : s≤d := by unfold d; omega
  change projectAt d (zeroOut (firstColumn l s z))=z j
  unfold projectAt
  rw [sum_eq_single d]
  · rw [Nat.sub_self,zeroOut,dif_pos hd,dif_pos (Nat.zero_le _)]
    have hh : (⟨d-s,by omega⟩ : Fin (l-s))=j := Fin.ext (show d-s=j.val by unfold d;omega)
    simp only [firstColumn,hs, and_self,dif_pos trivial,hh]
    rw [← mul_assoc,← mul_pow];simp
  · intro i hi hn
    have hi' := mem_range.mp hi
    rw [zeroOut,dif_pos (show i < l by omega)]
    by_cases h : d-i ≤ s
    · rw [dif_pos h]
      simp [firstColumn,show d-i≠0 by omega]
    rw [dif_neg h,mul_zero]
  · simp

theorem diag_exact (l s : ℕ) :
    LinearMap.range (pair l s).mulVecLin=ker (allDiag l s) := by
  have ha : Function.Surjective (allDiag l s) := fun z => ⟨_,diag_right_inverse l s z⟩
  have sub : LinearMap.range (pair l s).mulVecLin ≤ ker (allDiag l s) := by
    rintro _ ⟨x,rfl⟩
    rw [mem_ker]
    funext j
    have h := read_kills (l:=l) (s:=s) (d:=s+j.val) (by omega) (by omega)
    exact DFunLike.congr_fun h x
  apply Submodule.eq_of_le_of_finrank_eq sub
  have h := finrank_range_add_finrank_ker (pair l s).mulVecLin
  have h' := finrank_range_add_finrank_ker (allDiag l s)
  rw [kernel_dimension] at h
  rw [range_eq_top.mpr ha,finrank_top] at h'
  simp only [In,Out,finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin] at h h'
  rw [Nat.add_mul,one_mul] at h
  rw [Nat.mul_add,mul_one] at h'
  have arithmetic (R K : ℕ) (u : R+(s-l)=l*s+s) (v : l-s+K=l*s+l) : R=K := by omega
  exact arithmetic _ _ h h'

#print axioms diag_right_inverse
#print axioms diag_exact
end
end ResearchVerification.Friedland.RectH2.Chain
