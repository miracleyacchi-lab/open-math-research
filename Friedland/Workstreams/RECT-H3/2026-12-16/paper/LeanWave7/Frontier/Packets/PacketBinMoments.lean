import PacketBinFourier
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Field.GeomSum

/-!
# G49A §1.1: replace the truncated-polynomial basis by one moment vector

Let λ extract the last monomial in the interpolation matrix V. The rows
W_a(i)=λ_i t_i^(m-1-a) satisfy W V upper unitriangular and every shift
W_a diag(t^l)=W_(a-l) for l≤a. Thus positive markers kill constants;
each completed divided difference reads a literal coefficient window.
-/
namespace RectangularH3.Packet.Bin
open Matrix Finset

noncomputable section

variable {m : ℕ}

def moments (t w : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of (fun a i => w i * (t i)^(m-1-a.val))

theorem build_moments {t : Fin m → ℂ} (ht : Function.Injective t) :
    ∃ w : Fin m → ℂ, IsUnit (moments t w) ∧
      ∀ a k : Fin m, k ≤ a →
        (∑ i, moments t w a i * t i ^ k.val) = if k=a then 1 else 0 := by
  have hv : IsUnit (vandermonde t) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht))
  obtain ⟨w,hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hv
    (fun i => if i.val+1=m then (1:ℂ) else 0)
  have h (a k : Fin m) (hle : k ≤ a) :
      (∑ i, moments t w a i * t i ^ k.val) = if k=a then 1 else 0 := by
    let v : Fin m := ⟨m-1-a.val+k.val,by omega⟩
    have he := congrFun hw v
    change (∑ i, w i * t i ^ v.val) = (if v.val + 1 = m then (1:ℂ) else 0) at he
    have hv' : v.val+1=m ↔ k=a := by simp only [v,Fin.ext_iff]; omega
    simp only [hv'] at he
    rw [← he]
    exact Finset.sum_congr rfl (fun i _ => by
      simp only [moments,Matrix.of_apply,v,mul_assoc,pow_add])
  let A := moments t w * vandermonde t
  have hu : A.IsUpperTriangular := by
    intro i j hlt
    change j < i at hlt
    unfold A
    rw [Matrix.mul_apply]
    exact (h i j hlt.le).trans (if_neg hlt.ne)
  have diag (i : Fin m) : A i i = 1 := (h i i le_rfl).trans (if_pos rfl)
  have ha : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_of_isUpperTriangular hu]; simp [diag])
  refine ⟨w,?_,h⟩
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ha y
  exact ⟨(vandermonde t).mulVec x,(Matrix.mulVec_mulVec _ _ _).trans hx⟩

def dd (x y : ℂ) (u : ℕ) := ∑ l ∈ range u, x^l*y^(u-1-l)

theorem dd_ne {x y : ℂ} (h : x ≠ y) (u : ℕ) :
    dd x y u = (x^u-y^u)/(x-y) := (Commute.all x y).geom_sum₂ h u

def down (a : Fin m) (l : ℕ) : Fin m := ⟨a.val-l,by omega⟩

theorem window (t w Y : Fin m → ℂ) (a : Fin m) (u : ℕ) (hu : u≤a.val+1) (y : ℂ) :
    (∑ i, moments t w a i * dd (t i) y u * Y i) =
      ∑ l ∈ range u, y^(u-1-l) * ((moments t w).mulVec Y (down a l)) := by
  simp only [dd,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : m-1-(down a l).val=m-1-a.val+l := by
    have := mem_range.mp hl
    unfold down
    dsimp
    omega
  simp only [moments,Matrix.of_apply,he,pow_add]
  ac_rfl

end
#print axioms build_moments
#print axioms window
end RectangularH3.Packet.Bin
