import FourierPhysical129
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Turn a nonzero full-column minor of the actual radial/second-arm
submatrix into the checked batch test. Row and velocity positions are
literal rawJac positions. -/
namespace RectangularH3.FortyEight.Mixed.Fourier129
open Matrix MvPolynomial
noncomputable section
variable {r a b c : ℕ} {ι : Type*} [DecidableEq ι]
variable (owner : Fin r → ι) (slice : Fin c → ι)

abbrev BatchRow (a b : ℕ) (s : ι) := Fin a × Fin b × Slices slice s
abbrev BatchCol (s : ι) (d : Fin b) :=
  (Slices slice s × Fin r) ⊕ (Labels owner s × {j : Fin b // j ≠ d})

def batchVelocity {s : ι} {d : Fin b} :
    BatchCol owner slice s d → Velocity r a b c
  | .inl (k,i) => (i,.inr (.inr k.val))
  | .inr (i,j) => (i.val,.inr (.inl j.val))

def literalBatch (s : ι) (d : Fin b) :
    Matrix (BatchRow slice a b s) (BatchCol owner slice s d) (Poly r a b c) :=
  (rawJac r a b c).submatrix (fun p => (p.1,p.2.1,p.2.2.val))
    (batchVelocity owner slice)

def batchCoeff {s : ι} {d : Fin b} (w : Labels owner s → Fin b → ℂ)
    (ρ : Slices slice s → Fin r → ℂ) : BatchCol owner slice s d → ℂ
  | .inl (k,i) => -ρ k i
  | .inr (i,j) => w i j.val

theorem raw_mulvec (z : Raw r a b c) (s : ι) (d : Fin b)
    (w : Labels owner s → Fin b → ℂ) (ρ : Slices slice s → Fin r → ℂ)
    (hzero : ∀ t, w t d = 0)
    (i : Fin a) (j : Fin b) (k : Slices slice s) :
    ((literalBatch owner slice s d).map (eval z)).mulVec
      (batchCoeff owner slice w ρ) (i,j,k) =
    (∑ t : Labels owner s, z (.inr (t.val,k.val)) • pureSecondMap z t.val (w t)) j i -
      (∑ t : Fin r, ρ k t • radial (xAt z t) (yAt z t)) j i := by
  classical
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Matrix.map_apply,literalBatch,submatrix_apply,batchVelocity,batchCoeff,
    rawJac,eval_X,map_mul,map_zero,apply_ite,ite_mul,zero_mul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pureSecondMap,LinearMap.coe_mk,
    AddHom.coe_mk,radial]
  have hr : (∑ h : Slices slice s, ∑ t : Fin r,
      if h.val = k.val then xAt z t i * yAt z t j * (-ρ h t) else 0) =
      -(∑ t : Fin r, ρ k t * (yAt z t j * xAt z t i)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have htest (h : Slices slice s) : h.val = k.val ↔ h = k := Subtype.ext_iff.symm
    simp only [htest]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    ring
  have hu (t : Labels owner s) :
      (∑ l : {l : Fin b // l ≠ d}, if l.val = j then
        xAt z t.val i * z (.inr (t.val,k.val)) * w t l.val else 0) =
        z (.inr (t.val,k.val)) * (w t j * xAt z t.val i) := by
    let f (l : Fin b) := if l = j then xAt z t.val i * z (.inr (t.val,k.val)) * w t l else 0
    have hf : (∑ l : {l : Fin b // l ≠ d}, f l.val) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin b => l ≠ d), f l :=
      (Finset.sum_subtype (p := fun l : Fin b => l ≠ d) _ (fun l => by simp) f).symm
    change (∑ l : {l : Fin b // l ≠ d}, f l.val) = _
    rw [hf,Finset.sum_eq_single j]
    · dsimp only [f]
      rw [if_pos rfl]
      ring
    · intro l _ hlj
      simp [f,hlj]
    · intro ha
      have hj : j = d := by simpa using ha
      simp [f,hj,hzero t]
  change (∑ h : Slices slice s, ∑ t : Fin r,
      if h.val = k.val then xAt z t i * yAt z t j * (-ρ h t) else 0) +
    (∑ t : Labels owner s, ∑ l : {l : Fin b // l ≠ d},
        if l.val = j then xAt z t.val i * z (.inr (t.val,k.val)) * w t l.val else 0) = _
  rw [hr]
  simp_rw [hu]
  abel

def batchMinor (s : ι) (d : Fin b)
    (rows : BatchCol owner slice s d → BatchRow slice a b s) : Poly r a b c :=
  ((literalBatch owner slice s d).submatrix rows id).det

/-- A literal minor certifies exactly the raw arm/radial test used by
the quotient connector. The row map need not be assumed injective:
nonvanishing already implies no repetitions. -/
theorem raw_test_of_minor (z : Raw r a b c) (s : ι) (d : Fin b)
    (rows : BatchCol owner slice s d → BatchRow slice a b s)
    (hdet : eval z (batchMinor owner slice s d rows) ≠ 0) :
    RawArmTest owner slice z s d := by
  intro w ρ hw hsum
  let B := ((literalBatch owner slice s d).submatrix rows id).map (eval z)
  have hB : B.det ≠ 0 := by
    unfold batchMinor at hdet
    rw [(eval z).map_det] at hdet
    exact hdet
  have hvec : B.mulVec (batchCoeff owner slice w ρ) = 0 := by
    funext p
    have he := raw_mulvec owner slice z s d w ρ hw (rows p).1 (rows p).2.1 (rows p).2.2
    rw [hsum,sub_self] at he
    exact he
  have hcoef : batchCoeff (d := d) owner slice w ρ = 0 :=
    mulVec_injective_of_det_ne_zero hB (hvec.trans (mulVec_zero _).symm)
  intro t
  funext j
  by_cases hj : j = d
  · simpa [hj] using hw t
  · exact congrFun hcoef (.inr (t,⟨j,hj⟩))

#print axioms raw_mulvec
#print axioms raw_test_of_minor
end
end RectangularH3.FortyEight.Mixed.Fourier129
