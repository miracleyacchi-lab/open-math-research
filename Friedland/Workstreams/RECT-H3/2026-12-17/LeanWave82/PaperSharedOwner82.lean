import PaperOwnerPoly81
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace RectangularH3.Paper
open MvPolynomial
open scoped BigOperators
variable {K I J L S G : Type*} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  [Fintype L] [DecidableEq L]

/-- Only the columns of this minor are selected locally. Their entries
still use one variable per global physical label and coordinate. -/
noncomputable def sharedMinor82 (i : I) (j : J) (e : L ≃ OppLabel80 i j) (f : L ↪ S) :
    Matrix L L (MvPolynomial (OwnerVars81 S I J) K) :=
  (ownerPack81 (K := K)).submatrix (fun r => oppCells79 i j (e r)) f

omit [Fintype I] [Fintype J] in
theorem sharedMinor_nonzero82 (i : I) (j : J)
    (e : L ≃ OppLabel80 i j) (f : L ↪ S) :
    (sharedMinor82 (K := K) i j e f).det ≠ 0 := by
  classical
  let x := ownerPoint81 (K := K) i j e
  let z : OwnerVars81 S I J → K :=
    Sum.elim
      (fun p => (Function.partialInv f p.1).elim 0 (fun r => x (.inl (r,p.2))))
      (fun p => (Function.partialInv f p.1).elim 0 (fun r => x (.inr (r,p.2))))
  have hm : (sharedMinor82 (K := K) i j e f).map (eval z) =
      (ownerMinor81 (K := K) i j e).map (eval x) := by
    ext r t
    let p := oppCells79 i j (e r)
    change eval z (X (.inl (f t,p.1)) * X (.inr (f t,p.2))) =
      eval x (X (.inl (t,p.1)) * X (.inr (t,p.2)))
    simp only [map_mul,eval_X,z,Sum.elim_inl,Sum.elim_inr,
      Function.partialInv_left f.injective,Option.elim_some]
  have he : eval z ((sharedMinor82 (K := K) i j e f).det) = 1 := by
    calc
      _ = ((sharedMinor82 (K := K) i j e f).map (eval z)).det :=
        (eval z).map_det _
      _ = 1 := by rw [hm, ownerMinor_eval81, Matrix.det_one]
  intro hz
  rw [hz,map_zero] at he
  exact zero_ne_one he

variable [Fintype G] {T : G → Type*}
  [∀ g, Fintype (T g)] [∀ g, DecidableEq (T g)]

omit [Fintype I] [Fintype J] in
/-- No disjointness of the embeddings f is required between owners. -/
theorem shared_simultaneous82 [Infinite K] (i : G → I) (j : G → J)
    (e : ∀ g, T g ≃ OppLabel80 (i g) (j g)) (f : ∀ g, T g ↪ S)
    (extra : MvPolynomial (OwnerVars81 S I J) K) (he : extra ≠ 0) :
    ∃ z : OwnerVars81 S I J → K, eval z extra ≠ 0 ∧
      ∀ g, eval z ((sharedMinor82 (K := K) (i g) (j g) (e g) (f g)).det) ≠ 0 := by
  classical
  let p (g : G) := (sharedMinor82 (K := K) (i g) (j g) (e g) (f g)).det
  have hprod : (∏ g, p g) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun g _ => sharedMinor_nonzero82 (i g) (j g) (e g) (f g))
  have hn := mul_ne_zero he hprod
  have hw : ∃ z : OwnerVars81 S I J → K, eval z (extra * ∏ g, p g) ≠ 0 := by
    by_contra! h
    apply hn
    apply MvPolynomial.funext
    intro z
    simpa using h z
  obtain ⟨z,hz⟩ := hw
  have hz' : eval z extra ≠ 0 ∧ (∏ g, eval z (p g)) ≠ 0 := by
    simpa only [map_mul,map_prod,mul_ne_zero_iff] using hz
  exact ⟨z,hz'.1,fun g => Finset.prod_ne_zero_iff.mp hz'.2 g (by simp)⟩

#print axioms sharedMinor_nonzero82
#print axioms shared_simultaneous82
end RectangularH3.Paper
