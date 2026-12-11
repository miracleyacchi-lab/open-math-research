import ResearchVerification.Friedland.SquareH2.SatelliteSectorDispatch
import ResearchVerification.Friedland.SquareH2.SatelliteBudgetPlan
import ResearchVerification.Friedland.SquareH2.TripleOvermarkNormalization

/-! Reindex the assembled actual square satellite matrix back to
the precise raw overmark statement. Only the arithmetic BudgetPlan
existence is still a premise; no geometric witness is assumed. -/

namespace ResearchVerification.Friedland.SquareH2.SatelliteRawIntegration

open Matrix MvPolynomial SatelliteSquareLayout SatelliteSquareSupport
open SatelliteGlobalFamily SatelliteSectorDispatch
open scoped Nat BigOperators

variable {m d E : ℕ}

/-- The original m+d own point labels, without normalization or
additional coordinates, are equivalent to the actual layout labels. -/
def pointEquiv (L : Layout) (hk : marks L=m+d) :
    TripleKernelGroupAssembly.Marks m d ≃ Mark L :=
  finSumFinEquiv.trans (finCongr hk.symm)

def coordEquiv (L : Layout) (hm : width L=m) : Fin m ≃ Coord L :=
  finCongr hm.symm

def rowEquiv (L : Layout) (hm : width L=m) :
    TripleOvermarkCoordinates.Cell m ≃ Rows L :=
  (Equiv.refl (Fin 3)).prodCongr
    ((coordEquiv L hm).prodCongr (coordEquiv L hm))

def colEquiv (L : Layout) (hm : width L=m) (hk : marks L=m+d) :
    TripleKernelGroupAssembly.Col m d E ≃ Col L E :=
  ((pointEquiv L hk).prodCongr ((Equiv.refl (Fin 3)).sumCongr
    ((coordEquiv L hm).sumCongr (coordEquiv L hm)))).sumCongr
    (Equiv.refl (Fin E × Fin 3))

def rawPack (L : Layout) (hm : width L=m) (hk : marks L=m+d)
    (x : Mark L → Fin 3 → ℂ) (y z : Mark L → Coord L → ℂ)
    (u v : Fin E → Coord L → ℂ) :
    TripleOvermarkNormalization.RawParam m d E → ℂ
  | .inl (p,.inl i) => x (pointEquiv L hk p) i
  | .inl (p,.inr (.inl j)) => y (pointEquiv L hk p) (coordEquiv L hm j)
  | .inl (p,.inr (.inr j)) => z (pointEquiv L hk p) (coordEquiv L hm j)
  | .inr (p,.inl j) => u p (coordEquiv L hm j)
  | .inr (p,.inr j) => v p (coordEquiv L hm j)

/-- This is the literal original three-arm partial tangent, not a
new matrix having only the same number of rows and columns. -/
theorem matrix_eq (L : Layout) (hm : width L=m) (hk : marks L=m+d)
    (x : Mark L → Fin 3 → ℂ) (y z : Mark L → Coord L → ℂ)
    (u v : Fin E → Coord L → ℂ) :
    TripleOvermarkNormalization.rawMatrix (rawPack L hm hk x y z u v)=
      (actual L E x y z u v).submatrix (rowEquiv L hm) (colEquiv L hm hk) := by
  classical
  ext q c
  rcases q with ⟨l,j,k⟩
  rcases c with ⟨p,i|i|i⟩|⟨p,i⟩
  · rfl
  · change (if i=j then x (pointEquiv L hk p) l*z (pointEquiv L hk p) (coordEquiv L hm k) else 0)=
      (if coordEquiv L hm i=coordEquiv L hm j then
        x (pointEquiv L hk p) l*z (pointEquiv L hk p) (coordEquiv L hm k) else 0)
    simp only [Equiv.apply_eq_iff_eq]
  · change (if i=k then x (pointEquiv L hk p) l*y (pointEquiv L hk p) (coordEquiv L hm j) else 0)=
      (if coordEquiv L hm i=coordEquiv L hm k then
        x (pointEquiv L hk p) l*y (pointEquiv L hk p) (coordEquiv L hm j) else 0)
    simp only [Equiv.apply_eq_iff_eq]
  · rfl

/-- All genuine factors of any assembled common specialization give
a witness in the exact original raw family with the same rank. -/
theorem rank_transport (L : Layout) (hm : width L=m) (hk : marks L=m+d)
    (a b : Fin E → Block L) (w : Param L E → ℂ) :
    ∃ u : TripleOvermarkNormalization.RawParam m d E → ℂ,
      (TripleOvermarkNormalization.rawMatrix u).rank=((matrix L E a b).map (eval w)).rank := by
  let x := fun p i => eval w (xp L E p i)
  let y := fun p i => eval w (yp L E p i)
  let z := fun p i => eval w (zp L E p i)
  let u := fun p i => eval w (up L E a p i)
  let v := fun p i => eval w (vp L E b p i)
  refine ⟨rawPack L hm hk x y z u v,?_⟩
  rw [matrix_eq,Matrix.rank_submatrix,eval_matrix]
  rfl

/-- Discharging the explicit arithmetic classification of all
layouts will now give the complete original uniform square
overmark theorem. The following is deliberately conditional on
that classification, not an assertion that it is proved. -/
theorem raw_of_plans (h : ∀ L : Layout,Nonempty (BudgetPlan L)) :
    TripleOvermarkNormalization.RawOvermark := by
  intro m d E hm hd
  obtain ⟨L,hwidth,hmarks⟩ := exists_layout m d hm hd
  obtain ⟨P⟩ := h L
  obtain ⟨a,b,w,hw⟩ := rank_of_plan L P E
  obtain ⟨u,hu⟩ := rank_transport L hwidth hmarks a b w
  refine ⟨u,?_⟩
  rw [hu]
  simpa only [hwidth,hmarks,pow_two,mul_assoc] using hw

theorem normalized_of_plans (h : ∀ L : Layout,Nonempty (BudgetPlan L)) :
    OddHeadScheduleIntegration.NormalizedOvermark :=
  TripleOvermarkNormalization.normalized_of_raw (raw_of_plans h)

/-- The original square overmark target, with no extra mathematical
premise. The source depends on the complete symbolic classification
and the original finite tile proof scripts; compilation is required
before treating this theorem as Lean checked. -/
theorem raw_overmark : TripleOvermarkNormalization.RawOvermark :=
  raw_of_plans SatelliteBudgetPlan.all_plans

theorem normalized_overmark : OddHeadScheduleIntegration.NormalizedOvermark :=
  normalized_of_plans SatelliteBudgetPlan.all_plans

#print axioms raw_overmark
#print axioms normalized_overmark
#print axioms matrix_eq
#print axioms rank_transport
#print axioms raw_of_plans
#print axioms normalized_of_plans

end ResearchVerification.Friedland.SquareH2.SatelliteRawIntegration
