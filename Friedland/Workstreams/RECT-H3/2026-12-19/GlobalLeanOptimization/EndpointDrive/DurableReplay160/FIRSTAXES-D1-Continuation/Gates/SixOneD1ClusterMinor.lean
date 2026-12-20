import SixOneCauchyD1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix

/-- Legitimate entries of the original normalized d=1 cluster: first
ordinary, then one velocity row per label. The labels outside J are not
deleted from the symbolic polynomial: they have zero Y only at the witness. -/
def d1ClusterMinor {R L I : Type*} [CommRing R] [Fintype L]
    (on : I → L) (coeff : I → L → R) (speed : L → R)
    (Y : L → I ⊕ I → R) :
    Matrix (I ⊕ I) (I ⊕ I) R :=
  Matrix.of fun row col =>
    match row with
    | .inl i => Y (on i) col
    | .inr i => ∑ h, coeff i h * (speed h-speed (on i)) * Y h col

theorem d1ClusterMinor_map {R S L I : Type*} [CommRing R] [CommRing S] [Fintype L]
    (f : R →+* S) (on : I → L) (coeff : I → L → R) (speed : L → R)
    (Y : L → I ⊕ I → R) :
    (d1ClusterMinor on coeff speed Y).map f =
      d1ClusterMinor on (fun i h => f (coeff i h)) (fun h => f (speed h))
        (fun h c => f (Y h c)) := by
  ext i c
  cases i <;> simp [d1ClusterMinor, map_sum, map_mul, map_sub]

/-- The common variable space contains a middle-coordinate variable per
actual label and coordinate, and one speed variable per actual label. -/
noncomputable def d1ClusterPolynomial {K L A I : Type*} [Field K] [Fintype L]
    (on : I → L) (cols : I ⊕ I → A) (coeff : I → L → K) :
    Matrix (I ⊕ I) (I ⊕ I) (MvPolynomial ((L × A) ⊕ L) K) :=
  d1ClusterMinor on (fun i h => MvPolynomial.C (coeff i h))
    (fun h => MvPolynomial.X (.inr h))
    (fun h c => MvPolynomial.X (.inl (h,cols c)))

/-- Specialization of the literal polynomial to the chosen on-cluster and
exterior label axes. Off-witness labels keep their symbolic variables. -/
theorem d1Cluster_det_ne_zero
    {K L A I E : Type*} [Field K] [Fintype L] [Fintype I] [DecidableEq I]
    (label : I ⊕ (I ⊕ E) ≃ L) (cols : (I ⊕ I) ↪ A)
    (u w : L → K) (hu : Function.Injective u)
    (hw : ∀ j : I, w (label (.inr (.inl j))) ≠ 0) :
    (d1ClusterPolynomial (fun i => label (.inl i)) cols
      (fun i h => w h / (u h - u (label (.inl i))))).det ≠ 0 := by
  classical
  let _ : Fintype E := Fintype.ofInjective (fun e : E => label (.inr (.inr e)))
    (label.injective.comp (Sum.inr_injective.comp Sum.inr_injective))
  let on (i : I) : L := label (.inl i)
  let off (j : I) : L := label (.inr (.inl j))
  let μ (h : L) : K := match label.symm h with
    | .inr (.inl _) => 1
    | _ => 0
  let y (h : L) (a : A) : K := match label.symm h with
    | .inl j => if a = cols (.inl j) then 1 else 0
    | .inr (.inl j) => if a = cols (.inr j) then 1 else 0
    | .inr (.inr _) => 0
  let ev : MvPolynomial ((L × A) ⊕ L) K →+* K :=
    MvPolynomial.eval (Sum.elim (fun p => y p.1 p.2) μ)
  let C : Matrix I I K := Matrix.of (fun i j => w (off j)/(u (off j)-u (on i)))
  have hC : C.det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det C).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply cauchy_d1_mulVec_injective (u ∘ on) (u ∘ off) (w ∘ off)
    · exact hu.comp (label.injective.comp Sum.inl_injective)
    · exact hu.comp (label.injective.comp (Sum.inr_injective.comp Sum.inl_injective))
    · intro i j h
      have h' := label.injective (hu h)
      cases h'
    · exact hw
    · rfl
  have hm : (d1ClusterPolynomial on cols
      (fun i h => w h/(u h-u (on i)))).map ev =
      Matrix.fromBlocks 1 0 0 C := by
    rw [d1ClusterPolynomial, d1ClusterMinor_map]
    ext row c
    have hμ (i : I) : μ (on i) = 0 := by simp [μ,on]
    cases row with
    | inl i =>
      cases c with
      | inl j =>
        simp [d1ClusterMinor, ev, y, on, Matrix.one_apply, cols.injective.eq_iff, eq_comm]
      | inr j =>
        simp [d1ClusterMinor, ev, y, on, cols.injective.eq_iff]
    | inr i =>
      have hre (c : I ⊕ I) :
          (d1ClusterMinor on (fun i h => ev (MvPolynomial.C
            (w h / (u h-u (on i))))) (fun h => ev (MvPolynomial.X (.inr h)))
            (fun h c => ev (MvPolynomial.X (.inl (h, cols c))))) (.inr i) c =
          ∑ j : I, (w (off j) / (u (off j)-u (on i))) * y (off j) (cols c) := by
        simp only [d1ClusterMinor, Matrix.of_apply, ev, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_inl]
        rw [← label.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [hμ, μ, off]
      rw [hre]
      cases c with
      | inl j =>
        change (∑ l : I, (w (off l) / (u (off l)-u (on i))) * y (off l) (cols (.inl j))) = 0
        simp [off, y, cols.injective.eq_iff]
      | inr j =>
        change (∑ l : I, (w (off l) / (u (off l)-u (on i))) * y (off l) (cols (.inr j))) = C i j
        simp [off, y, C, cols.injective.eq_iff]
  intro h
  have he := congrArg ev h
  change ev ((d1ClusterPolynomial on cols (fun i h => w h/(u h-u (on i)))).det) = ev 0 at he
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, map_zero, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at he
  exact hC he

#print axioms d1Cluster_det_ne_zero
end RectangularH3.FirstAxes.SixOne
