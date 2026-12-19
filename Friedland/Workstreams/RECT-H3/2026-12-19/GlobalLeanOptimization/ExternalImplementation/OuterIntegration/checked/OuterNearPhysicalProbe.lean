import OuterNearCollisionReadback

namespace RectangularH3.PaperOuter44.Receiver
open Matrix RectangularH3.Packet
noncomputable section
variable {I W O : Type*} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]
variable {b c r m : ℕ}

/-- Actual two-factor rows in a fixed receiver, before owner projection. -/
def nearPairRows {J : Type*} (y : J → Coords b) (z : J → Coords c) :
    Matrix J (Fin b × Fin c) ℂ :=
  Matrix.of fun i p => y i p.1 * z i p.2

/-- A middle quotient coordinate and a single third quotient functional,
on the same uncompressed middle/third tensor coordinates. -/
def nearPhysicalProbe {J : Type*} (Q : Coords b →ₗ[ℂ] (J → ℂ))
    (T : Coords c →ₗ[ℂ] ℂ) :
    Matrix (Fin b × Fin c) J ℂ :=
  Matrix.of fun p j => Q (axis p.1) j * T (axis p.2)

private theorem near_axis_sum {k : ℕ} (f : Coords k) : ∑ i, f i • axis i=f := by
  funext p
  simp [Finset.sum_apply,axis]

/-- This projector evaluates real product rows by their actual two
projected factors, without choosing a new owner complement. -/
theorem near_pair_mul_probe {L J : Type*} (y : L → Coords b) (z : L → Coords c)
    (Q : Coords b →ₗ[ℂ] (J → ℂ)) (T : Coords c →ₗ[ℂ] ℂ) (i : L) (j : J) :
    (nearPairRows y z * nearPhysicalProbe Q T) i j = Q (y i) j * T (z i) := by
  have hQ : (∑ u, y i u * Q (axis u) j)=Q (y i) j := by
    have h := congrArg (fun w => Q w j) (near_axis_sum (y i))
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  have hT : (∑ v, z i v * T (axis v))=T (z i) := by
    have h := congrArg T (near_axis_sum (z i))
    simpa only [map_sum,map_smul,smul_eq_mul] using h
  rw [← hQ,← hT,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nearPairRows,nearPhysicalProbe,Matrix.of_apply]
  ring

/-- The physical probe annihilates any selected owner basis formed from
a literal owner middle row or a literal owner/full third row. -/
theorem near_probe_annihilates {L J : Type*} (y : L → Coords b) (z : L → Coords c)
    (Q : Coords b →ₗ[ℂ] (J → ℂ)) (T : Coords c →ₗ[ℂ] ℂ)
    (hA : ∀ i, Q (y i)=0 ∨ T (z i)=0) :
    nearPairRows y z * nearPhysicalProbe Q T=0 := by
  ext i j
  rw [near_pair_mul_probe]
  rcases hA i with h|h <;> simp [h]

omit [Fintype W] [DecidableEq I] [DecidableEq W] in
/-- An actual corrected row list on the one chosen third quotient axis
is read back by these owner-annihilating probes. -/
theorem near_collision_selected_probe
    (Dcorrect : Matrix (CollisionIndex I W) (Fin b × Fin c) ℂ)
    (S : CollisionSites I W m) (y : ListOf r b) (z : ListOf r c)
    (src : Fin m → Fin r) (s : Fin r → ℂ) (v : Fin m → ℂ)
    (Q : Coords b →ₗ[ℂ] (CollisionIndex I W → ℂ)) (T : Coords c →ₗ[ℂ] ℂ)
    (hD : Dcorrect=nearPairRows (collisionPhysical S y src s v)
      (fun row => z (src (Sum.elim S.evaluation (fun q => S.evaluation q.2) row))))
    (hZ : ∀ i, T (z (src (S.evaluation i)))=1) :
    Dcorrect*nearPhysicalProbe Q T=collisionReadback S y src s v Q := by
  rw [hD]
  ext row j
  rw [near_pair_mul_probe]
  have hz : T (z (src (Sum.elim S.evaluation (fun q => S.evaluation q.2) row)))=1 := by
    cases row <;> exact hZ _
  rw [hz,mul_one]
  rfl

#print axioms near_probe_annihilates
#print axioms near_collision_selected_probe
end
end RectangularH3.PaperOuter44.Receiver
