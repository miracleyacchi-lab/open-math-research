import MultiBlockSlice23
import PrototypeSolve24
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! Shared cyclic character tables convert a single literal multislot prototype
to every local target block, without assumptions on the prototype weights. -/

namespace RectangularH3.CyclicMultiBlock24

open scoped BigOperators
open Matrix

variable {F : Type*} [Field F]
variable {a s p q m n : ℕ}

abbrev Label := MultiBlock23.Label

/-- Fourier evaluation with fundamental characters as the columns. -/
def tableMap {l : ℕ} (K : Fin l → Fin l → F) (f : Fin l → F) : Fin l → F :=
  fun d => ∑ i, K i d * f i

/-- The literal prototype rank as arbitrary target coverage, with no padding. -/
abbrev ProtoFull
    (x : Fin s → Fin a → F) (y : Fin s → Fin m → F) (z : Fin s → Fin n → F)
    (bc : Fin a → Fin n → Fin p) (cc : Fin a → Fin m → Fin q) : Prop :=
  Prototype24.Local x y z bc cc

def cyclicX (x : Fin s → Fin a → F)
    (K : Fin p → Fin p → F) (H : Fin q → Fin q → F)
    (u : Fin a → Fin p) (v : Fin a → Fin q) : Label s p q → Fin a → F :=
  fun l i => x l.1 i * K l.2.1 (u i) * H l.2.2 (v i)

def cyclicY (y : Fin s → Fin m → F)
    (H : Fin q → Fin q → F) (e : Fin m → Fin q) : Label s p q → Fin m → F :=
  fun l β => y l.1 β * H l.2.2 (e β)

def cyclicZ (z : Fin s → Fin n → F)
    (K : Fin p → Fin p → F) (w : Fin n → Fin p) : Label s p q → Fin n → F :=
  fun l γ => z l.1 γ * K l.2.1 (w γ)

/-- Shared diagonal rescaling and independent Fourier reparametrizations for
all true B and C velocities. The colors are independent of the slot. -/
theorem local_of_proto
    (x : Fin s → Fin a → F) (y : Fin s → Fin m → F) (z : Fin s → Fin n → F)
    (K : Fin p → Fin p → F) (H : Fin q → Fin q → F)
    (u : Fin a → Fin p) (v : Fin a → Fin q)
    (e : Fin m → Fin q) (w : Fin n → Fin p)
    (bc : Fin a → Fin n → Fin p) (cc : Fin a → Fin m → Fin q)
    (hk : ∀ i d, K i d ≠ 0) (hh : ∀ j d, H j d ≠ 0)
    (hkb : ∀ i l γ, K i (bc l γ) = K i (u l) * K i (w γ))
    (hhc : ∀ j l β, H j (cc l β) = H j (v l) * H j (e β))
    (surjK : Function.Surjective (tableMap K))
    (surjH : Function.Surjective (tableMap H))
    (hp : ProtoFull x y z bc cc) :
    MultiBlock23.LocalFull (cyclicX x K H u v) (cyclicY y H e) (cyclicZ z K w) := by
  classical
  intro i j Q
  let D (l : Fin a) (β : Fin m) (γ : Fin n) := K i (bc l γ) * H j (cc l β)
  let Q' (l : Fin a) (β : Fin m) (γ : Fin n) := Q l β γ / D l β γ
  obtain ⟨aa,bb,dd,hp'⟩ := hp Q'
  choose BV hBV using fun (t : Fin s) (β : Fin m) =>
    surjK (fun d => K i d * H j (e β) * bb t β d)
  choose CV hCV using fun (t : Fin s) (γ : Fin n) =>
    surjH (fun d => H j d * K i (w γ) * dd t γ d)
  refine ⟨fun t l => aa t l * K i (u l) * H j (v l),
    fun t i' β => BV t β i', fun t j' γ => CV t γ j', ?_⟩
  intro l β γ
  have hB (t : Fin s) :
      (∑ i' : Fin p, cyclicX x K H u v (t,i',j) l * BV t β i' *
        cyclicZ z K w (t,i',j) γ) =
      D l β γ * (x t l * bb t β (bc l γ) * z t γ) := by
    calc
      _ = (x t l * H j (v l) * z t γ) * tableMap K (BV t β) (bc l γ) := by
        unfold tableMap
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i' _
        simp only [cyclicX, cyclicZ, hkb]
        ring
      _ = _ := by
        rw [hBV t β]
        simp only [D, hhc]
        ring
  have hC (t : Fin s) :
      (∑ j' : Fin q, cyclicX x K H u v (t,i,j') l *
        cyclicY y H e (t,i,j') β * CV t γ j') =
      D l β γ * (x t l * y t β * dd t γ (cc l β)) := by
    calc
      _ = (x t l * K i (u l) * y t β) * tableMap H (CV t γ) (cc l β) := by
        unfold tableMap
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j' _
        simp only [cyclicX, cyclicY, hhc]
        ring
      _ = _ := by
        rw [hCV t γ]
        simp only [D, hkb]
        ring
  calc
    _ = D l β γ * (∑ t : Fin s,
          (aa t l * y t β * z t γ +
           x t l * bb t β (bc l γ) * z t γ +
           x t l * y t β * dd t γ (cc l β))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [hB, hC]
        simp only [cyclicY, cyclicZ, D, hkb, hhc]
        ring
    _ = Q l β γ := by
        rw [hp']
        simp only [Q', div_eq_mul_inv]
        calc
          _ = Q l β γ * (D l β γ * (D l β γ)⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (mul_ne_zero (hk _ _) (hh _ _)), mul_one]

/-- A finite cyclic character table from a scalar. -/
def powTable {l : ℕ} (r : F) (i d : Fin l) : F := r ^ (d.val * i.val)

theorem powTable_nonzero {l : ℕ} {r : F} (hr : r ≠ 0) (i d : Fin l) :
    powTable r i d ≠ 0 :=
  pow_ne_zero _ hr

theorem powTable_add {l : ℕ} [NeZero l] {r : F} (hr : r ^ l = 1) (i d e : Fin l) :
    powTable r i (d+e) = powTable r i d * powTable r i e := by
  unfold powTable
  rw [Fin.val_add]
  simp only [pow_mul]
  rw [← pow_eq_pow_mod (d.val+e.val) hr, pow_add, mul_pow]

theorem tableMap_pow_surj {l : ℕ} {r : F}
    (hi : Function.Injective (fun d : Fin l => r ^ d.val)) :
    Function.Surjective (tableMap (powTable (l := l) r)) := by
  classical
  let V := Matrix.vandermonde (fun d : Fin l => r ^ d.val)
  have hv : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hi
  have hv' : Function.Surjective V.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hv))
  intro Q
  obtain ⟨f,hf⟩ := hv' Q
  refine ⟨f, ?_⟩
  funext d
  simpa [tableMap, powTable, V, Matrix.mulVec, dotProduct, Matrix.vandermonde,
    pow_mul] using congrFun hf d

/-- Cyclic specialization using only root tests and the shared integer colors.
No full numerical table or inverse is needed for Fourier evaluation. -/
theorem local_of_pow_proto [NeZero p] [NeZero q]
    (x : Fin s → Fin a → F) (y : Fin s → Fin m → F) (z : Fin s → Fin n → F)
    (r t : F)
    (hr0 : r ≠ 0) (ht0 : t ≠ 0) (hr : r ^ p = 1) (ht : t ^ q = 1)
    (hir : Function.Injective (fun i : Fin p => r ^ i.val))
    (hit : Function.Injective (fun j : Fin q => t ^ j.val))
    (u : Fin a → Fin p) (v : Fin a → Fin q) (e : Fin m → Fin q) (w : Fin n → Fin p)
    (hp : ProtoFull x y z (fun l γ => u l + w γ) (fun l β => v l + e β)) :
    MultiBlock23.LocalFull (cyclicX x (powTable r) (powTable t) u v)
      (cyclicY y (powTable t) e) (cyclicZ z (powTable r) w) := by
  exact local_of_proto x y z _ _ u v e w _ _ (powTable_nonzero hr0) (powTable_nonzero ht0)
    (fun i l γ => powTable_add hr i (u l) (w γ))
    (fun j l β => powTable_add ht j (v l) (e β))
    (tableMap_pow_surj hir) (tableMap_pow_surj hit) hp

#print axioms local_of_proto
#print axioms local_of_pow_proto

end RectangularH3.CyclicMultiBlock24

