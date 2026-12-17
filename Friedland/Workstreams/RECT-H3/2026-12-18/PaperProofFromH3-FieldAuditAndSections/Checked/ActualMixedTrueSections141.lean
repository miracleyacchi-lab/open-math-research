import ActualOutsideMixedBumpMem139
import KernelOrbit28

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial
open scoped BigOperators Matrix
noncomputable section
variable {r a b c : ℕ}

def trueLocalBlock141 (T : ConormalWord133 r a b c) (t : Fin r) :
    Matrix (PairIndex a b ⊕ Fin c) (PairIndex a b ⊕ Fin c)
      (MvPolynomial (Marks r a b c) ℂ) :=
  fun q p => ∑ i : TensorIndex a b c,
    pderiv (place t q) (rawJac r a b c i (t,order p)) * T i

theorem trueLocalBlock_eval141 (T : ConormalWord133 r a b c)
    (z : Marks r a b c → ℂ) (t : Fin r) :
    (trueLocalBlock141 T t).map (eval z) = block z (eval z ∘ T) t := by
  ext q p
  change (eval z) (∑ i : TensorIndex a b c,
    pderiv (place t q) (rawJac r a b c i (t,order p)) * T i) = _
  simp only [map_sum,map_mul]
  have e := contracted_entry z (eval z ∘ T) t t q p
  rw [if_pos rfl] at e
  exact e

theorem trueLocalBlock_equivariant141 (T : ConormalWord133 r a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (z : Marks r a b c → ℂ) (g : Equiv.Perm (Fin r)) (t : Fin r) :
    (trueLocalBlock141 T t).map (eval (z ∘ markAction a b c g)) =
      (trueLocalBlock141 T (g t)).map (eval z) := by
  rw [trueLocalBlock_eval141,trueLocalBlock_eval141,hT]
  have hH : pairH (z ∘ markAction a b c g) (eval z ∘ T) t =
      pairH z (eval z ∘ T) (g t) := rfl
  have hD : pairD (z ∘ markAction a b c g) (eval z ∘ T) t =
      pairD z (eval z ∘ T) (g t) := rfl
  change fromBlocks _ _ _ _ = fromBlocks _ _ _ _
  rw [hH,hD]

theorem trueLocalSection_through141 (T : ConormalWord133 r a b c)
    (z : Marks r a b c → ℂ) (t : Fin r)
    (hmax : ∀ x, Gale.rankC ((trueLocalBlock141 T t).map (eval x)) ≤
      Gale.rankC ((trueLocalBlock141 T t).map (eval z)))
    (v : PairIndex a b → ℂ) (hv : v ∈ radical z (eval z ∘ T) t) :
    ∃ W : PairIndex a b ⊕ Fin c → MvPolynomial (Marks r a b c) ℂ,
      (∀ q, eval z (W (.inl q)) = v q) ∧
      Contact.Generic (fun x =>
        ((trueLocalBlock141 T t).map (eval x)).mulVec (eval x ∘ W) = 0) := by
  obtain ⟨u,hu⟩ := (project_radical (pairH z (eval z ∘ T) t)
    (pairD z (eval z ∘ T) t) v).mpr hv
  change block z (eval z ∘ T) t *ᵥ Sum.elim v u = 0 at hu
  rw [← trueLocalBlock_eval141] at hu
  obtain ⟨W,hW,hK⟩ := RectangularH3.FortyEight.section_at_max28
    (trueLocalBlock141 T t) z hmax (Sum.elim v u) hu
  exact ⟨W, fun q => congrFun hW (.inl q), hK⟩

#print axioms trueLocalBlock_eval141
#print axioms trueLocalBlock_equivariant141
#print axioms trueLocalSection_through141
end
end RectangularH3.FortyEight.Mixed
