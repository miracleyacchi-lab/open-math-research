import EvenDivisorQuadraticVelocity1225
import Mathlib.LinearAlgebra.Vandermonde
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators

/-- Section 6.157: k ordinary initial positions, then D width-one
interval/mark pairs. These are original exponents, not independent copies
of the receiving rows. -/
def rowExponent1302 (k D : ℕ) (i : Fin (k+D)) : Fin (k+2*D) :=
  ⟨if i.val<k then i.val else k+2*(i.val-k), by
    split <;> omega⟩

def markExponent1302 (k D : ℕ) (j : Fin D) : Fin (k+2*D) :=
  ⟨k+2*j.val+1,by omega⟩

def predecessor1302 (k D : ℕ) (j : Fin D) : Fin (k+D) :=
  ⟨k+j.val,by omega⟩

theorem rowExponent_injective1302 (k D : ℕ) :
    Function.Injective (rowExponent1302 k D) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp only [rowExponent1302] at hh
  split at hh <;> split at hh <;> omega

theorem markExponent_injective1302 (k D : ℕ) :
    Function.Injective (markExponent1302 k D) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  dsimp [markExponent1302] at hh
  omega

theorem predecessor_injective1302 (k D : ℕ) :
    Function.Injective (predecessor1302 k D) := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  dsimp [predecessor1302] at hh
  omega

theorem row_mark_disjoint1302 (k D : ℕ) (i : Fin (k+D)) (j : Fin D) :
    rowExponent1302 k D i ≠ markExponent1302 k D j := by
  intro h
  have hh := congrArg Fin.val h
  simp only [rowExponent1302,markExponent1302] at hh
  split at hh <;> omega

theorem row_before_last1302 (k D : ℕ) (hD : 0<D) (i : Fin (k+D)) :
    (rowExponent1302 k D i).val+1<k+2*D := by
  unfold rowExponent1302
  simp only
  split <;> omega

theorem row_next_mark_iff1302 (k D : ℕ) (i : Fin (k+D)) (j : Fin D) :
    (rowExponent1302 k D i).val+1=(markExponent1302 k D j).val ↔
      i=predecessor1302 k D j := by
  simp only [rowExponent1302,markExponent1302,predecessor1302]
  constructor
  · intro h
    apply Fin.ext
    change i.val = k+j.val
    split at h <;> omega
  · rintro rfl
    rw [if_neg (by omega : ¬k+j.val<k)]
    simp

/-- The explicit common Y-frame and marked kernel for the first partners
of §6.157. Monomials suffice for this h=1 step: no retained exponent
is the last exponent, so multiplication by T stays below degree m.
The higher-h interpolation step is a separate requirement. -/
theorem exists_marked_moment_frame1302 (k D : ℕ) (hk : 0<k) (hD : 0<D) :
    ∃ (t : Fin (k+2*D)→ℂ)
      (Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ)
      (w : Fin D→Fin (k+2*D)→ℂ),
      Function.Injective t ∧ Function.Surjective Y.mulVec ∧
      (∀ j, Y ⟨0,by omega⟩ j=1) ∧
      (∀ j, Y.mulVec (w j)=0) ∧
      (∀ j, Y.mulVec (fun i=>t i*w j i)=
        fun i=>if i=predecessor1302 k D j then 1 else 0) := by
  classical
  let t : Fin (k+2*D)→ℂ := fun i=>i.val
  have ht : Function.Injective t := by
    intro i j h
    apply Fin.ext
    exact Nat.cast_injective h
  let M := (Matrix.vandermonde t).transpose
  have hd : M.det≠0 := by
    change (Matrix.vandermonde t).transpose.det≠0
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ht
  have hM : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  let Y : Matrix (Fin (k+D)) (Fin (k+2*D)) ℂ :=
    fun i l=>t l^(rowExponent1302 k D i).val
  choose w hw using fun j : Fin D =>
    hM (fun p=>if p=markExponent1302 k D j then 1 else 0)
  refine ⟨t,Y,w,ht,?_,?_,?_,?_⟩
  · intro z
    let z' : Fin (k+2*D)→ℂ := Function.extend (rowExponent1302 k D) z (fun _=>0)
    obtain ⟨v,hv⟩:=hM z'
    refine ⟨v,?_⟩
    funext i
    have hi:=congrFun hv (rowExponent1302 k D i)
    have hz : z' (rowExponent1302 k D i)=z i :=
      (rowExponent_injective1302 k D).extend_apply _ _ _
    rw [hz] at hi
    simpa [M,Y,Matrix.mulVec,dotProduct,Matrix.vandermonde] using hi
  · intro j
    change t j^(rowExponent1302 k D ⟨0,by omega⟩).val=1
    simp [rowExponent1302,hk]
  · intro j
    funext i
    have hv:=congrFun (hw j) (rowExponent1302 k D i)
    rw [if_neg (row_mark_disjoint1302 k D i j)] at hv
    simpa [M,Y,Matrix.mulVec,dotProduct,Matrix.vandermonde] using hv
  · intro j
    funext i
    let q : Fin (k+2*D) :=
      ⟨(rowExponent1302 k D i).val+1,row_before_last1302 k D hD i⟩
    have hv:=congrFun (hw j) q
    have hq : (q=markExponent1302 k D j) ↔ i=predecessor1302 k D j := by
      rw [Fin.ext_iff]
      exact row_next_mark_iff1302 k D i j
    rw [show (if q=markExponent1302 k D j then (1:ℂ) else 0)=
        (if i=predecessor1302 k D j then 1 else 0) by
          by_cases he : i=predecessor1302 k D j
          · simp [he,hq.mpr he]
          · have hn : q≠markExponent1302 k D j := fun h=>he (hq.mp h)
            simp [he,hn]] at hv
    change (∑ l, t l^(rowExponent1302 k D i).val*(t l*w j l))=_
    have hv' : (∑ l, t l^q.val*w j l)=
        (if i=predecessor1302 k D j then 1 else 0) := by
      simpa [M,Matrix.mulVec,dotProduct,Matrix.vandermonde] using hv
    rw [←hv']
    apply Finset.sum_congr rfl
    intro l _
    dsimp [q]
    rw [pow_succ,mul_assoc]

#print axioms exists_marked_moment_frame1302
end RectangularH3.EvenDivisor
