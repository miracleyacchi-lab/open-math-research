import X2PhysicalColumnScale0203
import X2ActualFullFreeOrbit0134
import X2NonzeroColumnScale0203

namespace RectangularH3.X2
open RectangularH3.X1
noncomputable section

variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}

def X2RawReceiver0134.scaleFactors0245
    (A : X2RawReceiver0134 K G I J B Q T W WP WC) (dy dz : K) :
    X2RawReceiver0134 K G I J B Q T W WP WC :=
  ⟨fun u => (A.donor u).scaleYZ0203 dy dz,A.w,A.wp,A.wc,A.anchor⟩

variable [∀u,Fintype (B u)]

theorem core_scale_factors0245
    (A : X2RawReceiver0134 K G I J B Q T W WP WC) (dy dz : K) (i j : G)
    (m : coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)
    (r : I×J) : (A.scaleFactors0245 dy dz).core i j m r = dy*dz*A.core i j m r := by
  rcases m with p|q
  · cases p <;> simp only [X2RawReceiver0134.core,literalCoreColumn0134,primaryColumn0134,
        X2RawReceiver0134.scaleFactors0245,ordinary_scale_yz0203,primary_scale_yz0203]
  · cases q with
    | routineOrd l => exact ordinary_scale_yz0203 (A.donor j) dy dz _ r
    | specialOrd l => exact ordinary_scale_yz0203 (A.donor j) dy dz _ r
    | routineDiff l w => exact secondary_scale_yz0203 (A.donor j) dy dz (A.anchor j) _ (A.w j w) r
    | specialDiff l w => exact secondary_scale_yz0203 (A.donor j) dy dz ((A.donor j).slope (.inr (.inr l))) _ (A.wc j w) r

variable [Fintype I] [Fintype J]
variable [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]

theorem whole_free_scale_factors_rank0245
    (A : X2RawReceiver0134 K G I J B Q T W WP WC) (dy dz : K)
    (hY : dy≠0) (hZ : dz≠0) (i j : G) (s : Finset (rawBasic0134 (B:=B))) :
    (augmentedFreeThird0134 ((A.scaleFactors0245 dy dz).core i j)
      (A.scaleFactors0245 dy dz).freeBasicY s).rank =
      (augmentedFreeThird0134 (A.core i j) A.freeBasicY s).rank := by
  let d : coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j ⊕ (s×J) → K :=
    Sum.elim (fun _ => dy*dz) (fun _ => dy)
  apply rank_eq_of_nonzero_column_scale0203 _ _ d
  · rintro (p|q)
    · exact mul_ne_zero hY hZ
    · exact hY
  · rintro (p|⟨l,j⟩)
    · funext r
      exact core_scale_factors0245 A dy dz i j p r
    · funext r
      change (dy*A.freeBasicY l r.1) * Pi.basisFun K J j r.2 =
        dy*(A.freeBasicY l r.1 * Pi.basisFun K J j r.2)
      exact mul_assoc _ _ _

#print axioms whole_free_scale_factors_rank0245

#print axioms core_scale_factors0245
end
end RectangularH3.X2
