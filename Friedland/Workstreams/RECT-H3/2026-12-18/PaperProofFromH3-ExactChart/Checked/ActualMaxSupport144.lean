import ActualJointConormalMatrices144
import Mathlib.Data.Nat.Find

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {a b c : ℕ}

abbrev MaxJac144 (r : ℕ) (z : Marks r a b c → ℂ) :=
  ∀ x, Gale.rankC ((rawJac r a b c).map (eval x)) ≤ Gale.rankC ((rawJac r a b c).map (eval z))

/-- The selected conormal has maximal support on the actual joint incidence
at maximal-Jacobian marks, simultaneously with any finite witnessed tests. -/
theorem actualMaxSupport144 (h : Strict a b c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (n : ℕ)
    (f : Fin n → MvPolynomial (JointVars144 (expected a b c) a b c) ℂ)
    (hf : ∀ i, ∃ (z : Marks (expected a b c) a b c → ℂ) (v : TensorIndex a b c → ℂ),
      MaxJac144 (expected a b c) z ∧ IsConormal133 z v ∧ eval (Sum.elim z v) (f i) ≠ 0) :
    ∃ (T : ConormalWord133 (expected a b c) a b c) (p : ℕ),
      (∀ (z : Marks (expected a b c) a b c → ℂ) (v : TensorIndex a b c → ℂ),
        MaxJac144 (expected a b c) z → IsConormal133 z v → (supportMatrix144 v).rank ≤ p) ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => MaxJac144 (expected a b c) z ∧ (eval z ∘ T) ≠ 0 ∧
        (supportMatrix144 (eval z ∘ T)).rank = p ∧
        ∀ i, eval (Sum.elim z (eval z ∘ T)) (f i) ≠ 0) := by
  classical
  let R := expected a b c
  let Good (p : ℕ) := ∃ (z : Marks R a b c → ℂ) (v : TensorIndex a b c → ℂ),
    MaxJac144 R z ∧ IsConormal133 z v ∧ (supportMatrix144 v).rank = p
  let p := Nat.findGreatest Good c
  have hmax := max_rank28 (rawJac R a b c)
  obtain ⟨z,hz⟩ := hmax.nonempty
  have h0 : Good 0 := by
    refine ⟨z,0,hz,?_,?_⟩
    · exact Matrix.mulVec_zero _
    · have hzero : supportMatrix144 (0 : TensorIndex a b c → ℂ) = 0 := by
        ext i j
        rfl
      rw [hzero,Matrix.rank_zero]
  obtain ⟨x,u,hx,hu,hpu⟩ := Nat.findGreatest_spec (P := Good) (Nat.zero_le c) h0
  have hismax (z : Marks R a b c → ℂ) (v : TensorIndex a b c → ℂ)
      (hz : MaxJac144 R z) (hv : IsConormal133 z v) : (supportMatrix144 v).rank ≤ p :=
    Nat.le_findGreatest (P := Good) (by simpa using (Matrix.rank_le_card_width (supportMatrix144 v)))
      ⟨z,v,hz,hv,rfl⟩
  have hpu' : p ≤ ((jointSupport144 R a b c).map (eval (Sum.elim x u))).rank := by
    rw [jointSupport_eval144,hpu]
  obtain ⟨g,hgu,heg⟩ := oneRankTest144 (jointSupport144 R a b c) x u p hpu'
  let F : Fin (n+1) → MvPolynomial (JointVars144 R a b c) ℂ := Fin.snoc f g
  have hF (i : Fin (n+1)) : ∃ (z : Marks R a b c → ℂ) (v : TensorIndex a b c → ℂ),
      MaxJac144 R z ∧ IsConormal133 z v ∧ eval (Sum.elim z v) (F i) ≠ 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨x,u,hx,hu,by simpa [F] using hgu⟩
    · simpa [F] using hf j
  obtain ⟨T,hTs,hT,hG⟩ := invariantConormalTests144 h hfail (n+1) F hF
  refine ⟨T,p,hismax,hTs,hT,(hmax.and hG).mono ?_⟩
  rintro y ⟨hy,hn,hfy⟩
  have hv : eval (Sum.elim y (eval y ∘ T)) g ≠ 0 := by simpa [F] using hfy (Fin.last n)
  have hp := heg y _ hv
  rw [jointSupport_eval144] at hp
  refine ⟨hy,hn,le_antisymm (hismax y _ hy (hT y)) hp,fun i => ?_⟩
  simpa [F] using hfy i.castSucc

#print axioms actualMaxSupport144
end
end RectangularH3.FortyEight.Mixed
