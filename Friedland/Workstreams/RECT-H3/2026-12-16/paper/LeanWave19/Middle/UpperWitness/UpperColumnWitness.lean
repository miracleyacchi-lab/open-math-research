import UpperColumnSchedule
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Literal quotient maps for crossed marked cells (EXCEPTIONAL_COLUMNS §1).
The same F simultaneously detects every marked row. Quotient frames in the
individual columns are surjective, not artificially enlarged output spaces. -/
namespace RectangularH3.Packet.Upper.Columns
open scoped BigOperators Matrix

variable {A B k : ℕ} {K : Type*} [Field K]

def rows {q : Fin B → ℕ} (hk : k≤A) (hq : ∀ j, q j≤A) (hm : 0<k)
    (j : Fin B) (s : Fin (q j)) : Fin A :=
  if _h : s.val<k then
    ⟨tokenRow (k:=k) q j s.val,(Nat.mod_lt _ hm).trans_le hk⟩
  else ⟨s.val,s.isLt.trans_le (hq j)⟩

theorem rows_inj {q : Fin B → ℕ} (hk : k≤A) (hq : ∀ j, q j≤A)
    (hm : 0<k) (j : Fin B) : Function.Injective (rows hk hq hm j) := by
  intro s t hs
  have he := congrArg Fin.val hs
  by_cases hi : s.val<k <;> by_cases hj : t.val<k
  · have hh : tokenRow (k:=k) q j s.val=tokenRow (k:=k) q j t.val := by
      simpa [rows,hi,hj] using he
    exact Fin.ext (cyclic_inj hi hj hh)
  · have hh : tokenRow (k:=k) q j s.val=t.val := by simpa [rows,hi,hj] using he
    have hl : tokenRow (k:=k) q j s.val<k := Nat.mod_lt _ hm
    omega
  · have hh : s.val=tokenRow (k:=k) q j t.val := by simpa [rows,hi,hj] using he
    have hl : tokenRow (k:=k) q j t.val<k := Nat.mod_lt _ hm
    omega
  · exact Fin.ext (by simpa [rows,hi,hj] using he)

def centerMatrix {R : Type*} [Semiring R] {q : Fin B → ℕ} (hk : k≤A)
    (F : ∀ j, Matrix (Fin (q j)) (Fin A) R) (Y : Fin B → Fin k → R) :
    Matrix (Σ j,Fin (q j)) (Fin k × Fin k) R :=
  fun r p => F r.1 r.2 (Fin.castLE hk p.1) * Y r.1 p.2

noncomputable def coordinateFrame {q : Fin B → ℕ} (hk : k≤A) (hq : ∀ j, q j≤A) (hm : 0<k)
    (j : Fin B) : Matrix (Fin (q j)) (Fin A) K :=
  fun s t => if t=rows hk hq hm j s then 1 else 0

theorem coordinate_surjective {q : Fin B → ℕ} (hk : k≤A) (hq : ∀ j, q j≤A)
    (hm : 0<k) (j : Fin B) : Function.Surjective (coordinateFrame (K:=K) hk hq hm j).mulVec := by
  classical
  intro w
  let f := rows hk hq hm j
  let x : Fin A → K := fun t => if h : ∃ s, f s=t then w h.choose else 0
  refine ⟨x,?_⟩
  funext s
  have he : ∃ a, f a=f s := ⟨s,rfl⟩
  have hf : he.choose=s := rows_inj hk hq hm j he.choose_spec
  have hx : x (f s)=w s := by
    dsimp only [x]
    rw [dif_pos he,hf]
  change (∑ t, (if t=f s then 1 else 0)*x t)=w s
  simpa [ite_mul] using hx

theorem center_detects {q : Fin B → ℕ} (hk : k≤A) (hq : ∀ j, q j≤A)
    (hm : 0<k) (hbal : k*k ≤ ∑ j,min (q j) k)
    {z : Fin B → K} (hz : Function.Injective z) :
    Function.Injective (centerMatrix hk (coordinateFrame hk hq hm) (fun j v => z j ^ v.val)).mulVec := by
  classical
  let Y : Fin B → Fin k → K := fun j v => z j ^ v.val
  let M := centerMatrix hk (coordinateFrame (K:=K) hk hq hm) Y
  intro x x' he
  have hM : M.mulVec (x-x')=0 := by
    rw [Matrix.mulVec_sub,he,sub_self]
  funext p
  obtain ⟨J,u,hu⟩ := row_has_columns q hbal p.1
  have detect (l : Fin k) : ∑ t, (x-x') (p.1,t) * (z (J l)) ^ t.val = 0 := by
    have huq : u l<q (J l) := (hu l).1.trans_le (min_le_left ..)
    have huk : u l<k := (hu l).1.trans_le (min_le_right ..)
    let U : Fin (q (J l)) := ⟨u l,huq⟩
    have hproj : rows hk hq hm (J l) U = Fin.castLE hk p.1 := by
      apply Fin.ext
      simp only [rows,U,huk,dif_pos,Fin.val_castLE]
      exact (hu l).2
    have h := congrFun hM (Sigma.mk (J l) U)
    simp only [M,Matrix.mulVec,dotProduct,centerMatrix,coordinateFrame,hproj,
      Fin.castLE_inj,Pi.zero_apply] at h
    rw [Fintype.sum_prod_type] at h
    simp only [ite_mul,zero_mul,one_mul] at h
    simp only [Finset.sum_ite_irrel] at h
    simpa [Y,mul_comm] using h
  have e := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (hz.comp J.injective) detect
  have he' := congrFun e p.2
  exact sub_eq_zero.mp he'

#print axioms rows_inj
#print axioms coordinate_surjective
#print axioms center_detects
end RectangularH3.Packet.Upper.Columns
