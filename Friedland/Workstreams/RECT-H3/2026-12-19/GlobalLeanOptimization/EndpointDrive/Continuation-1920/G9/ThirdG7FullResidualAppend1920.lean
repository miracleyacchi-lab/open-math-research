import ThirdG7PathStackedCoordinates1828
import ThirdG7AppendSlots1759

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I S : Type*} [Field K] [Fintype I] [Fintype S] [DecidableEq S]
  {m k : ℕ}

/-- Exact one-sided residual slots on the chosen original stacked chart.
Used for the left variable in the paired branch, and for each one-sided
radical branch with the companion fixed to zero. -/
noncomputable def g7AppendedRepresentative
    (d : MvPolynomial (Fin m) K)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (e : {i // i ∉ Set.range c} ≃ Fin k) :
    I → Localization.Away (rename (Fin.castAdd k) d) :=
  let d' := rename (Fin.castAdd k) d
  let g := g7AppendPathMap d k
  let w := fun j => algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
    (X (Fin.natAdd m (e j)))
  g7RationalRepresentativeFill d' (A.map g) c 0 w

theorem g7_appended_representative_readback
    (d : MvPolynomial (Fin m) K)
    (A : Matrix S I (Localization.Away d)) (c : S ↪ I)
    (hp : IsUnit (A.submatrix id c).det) (e : {i // i ∉ Set.range c} ≃ Fin k)
    (z : Fin m → K) (hd : eval z d ≠ 0) (x : I → K)
    (hx : A.map (g7PathEval d z hd) *ᵥ x = 0) :
    let s : Fin k → K := fun i => x (e.symm i).val
    let t : Fin (m+k) → K := fun i => Fin.addCases z s i
    let d' := rename (Fin.castAdd k) d
    ∃ ht : eval t d' ≠ 0,
      (fun i => g7PathEval d' t ht (g7AppendedRepresentative d A c e i)) = x := by
  classical
  dsimp only
  let s : Fin k → K := fun i => x (e.symm i).val
  let t : Fin (m+k) → K := fun i => Fin.addCases z s i
  let d' := rename (Fin.castAdd k) d
  let g := g7AppendPathMap d k
  have ht : eval t d' ≠ 0 := by rwa [g7_append_old_parameters]
  let f := g7PathEval d' t ht
  have hp' : IsUnit (((A.map g).submatrix id c).det) := by
    change IsUnit (g.mapMatrix (A.submatrix id c)).det
    rw [← g.map_det]
    exact hp.map g
  have hM : (A.map g).map f = A.map (g7PathEval d z hd) := by
    ext i j
    exact g7_append_path_specialization d z s hd (A i j)
  refine ⟨ht,?_⟩
  change (fun i => f (g7RationalRepresentativeFill d' (A.map g) c 0
    (fun j => algebraMap (MvPolynomial (Fin (m+k)) K) (Localization.Away d')
      (X (Fin.natAdd m (e j)))) i)) = x
  apply g7_rational_representative_readback d' t ht (A.map g) c hp' 0 _ x
  · intro j
    have h := g7_append_new_slot_value d z s hd (e j)
    exact h.trans (by simp [s])
  · change ((A.map g).map f) *ᵥ x = (fun i : S => f ((0 : S → Localization.Away d') i))
    rw [hM,hx]
    exact funext fun i => (map_zero f).symm

#print axioms g7_appended_representative_readback
end RectangularH3.ThirdG9
