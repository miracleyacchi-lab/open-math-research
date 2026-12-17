import PaperMovingMarkConormal75
import Mathlib.Algebra.MvPolynomial.Rename
open scoped BigOperators
namespace RectangularH3.Paper
section
variable {K L : Type*} [Field K] {a b : ℕ}

def pairVarMap75 (e : MarkedTag75 a b ↪ L) :
    MarkedVar75 a b ↪ (L × (Fin a ⊕ Fin b)) where
  toFun x := (e x.1,x.2)
  inj' := fun _ _ h => Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun q : L × (Fin a ⊕ Fin b) => q.2) h)

noncomputable def pairGuard75 (e : MarkedTag75 a b ↪ L) :
    MvPolynomial (L × (Fin a ⊕ Fin b)) K :=
  MvPolynomial.rename (pairVarMap75 e) (movingTwoRows75 (K:=K)).det

theorem pairGuard_nonzero75 (ha : 2≤a) (hb : 2≤b) (e : MarkedTag75 a b ↪ L) :
    pairGuard75 (K:=K) e ≠ 0 := by
  intro h
  have inj := MvPolynomial.rename_injective (R:=K) (pairVarMap75 e) (pairVarMap75 e).injective
  apply movingTwo_det_nonzero75 (K:=K) ha hb
  apply inj
  exact h.trans (map_zero _).symm

theorem all_pairs_guard75 {D : Type*} [Fintype D] (ha : 2≤a) (hb : 2≤b)
    (e : D → MarkedTag75 a b ↪ L) :
    ∃ G : MvPolynomial (L × (Fin a ⊕ Fin b)) K, G ≠ 0 ∧
      ∀ r, MvPolynomial.eval r G ≠ 0 → ∀ d,
        MvPolynomial.eval (r ∘ pairVarMap75 (e d)) (movingTwoRows75 (K:=K)).det ≠ 0 := by
  classical
  refine ⟨∏ d, pairGuard75 (K:=K) (e d), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun d _ => pairGuard_nonzero75 ha hb (e d))
  · intro r hr d
    rw [map_prod] at hr
    have hd := Finset.prod_ne_zero_iff.mp hr d (Finset.mem_univ d)
    rwa [pairGuard75,MvPolynomial.eval_rename] at hd
end
#print axioms all_pairs_guard75
end RectangularH3.Paper
