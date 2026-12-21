import X2FullFreeColumnRank0134
import X2AugmentedRawRank0134

namespace RectangularH3.X2
open RectangularH3.X1
open Module

variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}

abbrev rawBasic0134 := Σ u, B u

def X2RawReceiver0134.freeBasicY (A : X2RawReceiver0134 K G I J B Q T W WP WC) :
    rawBasic0134 (B:=B) → I → K :=
  fun l => (A.donor l.1).y (.inl l.2)

/-- Literal stored z recovers exactly the ordinary column at this label,
while varying free z ranges over the whole subspace used by X.1. -/
theorem free_basic_read_original0134
    (A : X2RawReceiver0134 K G I J B Q T W WP WC) (l : rawBasic0134 (B:=B)) :
    freeThirdColumn0134 (A.freeBasicY l) ((A.donor l.1).z (.inl l.2)) =
      ordinary0134 (A.donor l.1) (.inl l.2) := rfl

theorem free_basic_y_orbit0134
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (π : ∀ u,Equiv.Perm (B u)) (l : rawBasic0134 (B:=B)) :
    (A.relabel π).freeBasicY (Equiv.sigmaCongrRight π l) = A.freeBasicY l := by
  change ((A.donor l.1).relabel (π l.1)).y (.inl (π l.1 l.2)) =
    (A.donor l.1).y (.inl l.2)
  exact literal_y_relabel_apply0134 (A.donor l.1) (π l.1) (.inl l.2)

variable [∀ u,Fintype (B u)]
variable [Fintype I] [Fintype J] [DecidableEq (rawBasic0134 (B:=B))]
variable [∀ u,Fintype (Q u)] [∀ u,Fintype (T u)] [∀ u,Fintype (W u)]
variable [∀ u,Fintype (WP u)] [∀ u,Fintype (WC u)]

/-- Actual rank covariance of the whole-free-block augmented matrix,
with two distinguished donors' H0 and A-slot on the same raw record. -/
theorem augmented_full_free_rank_orbit0134
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : Finset (rawBasic0134 (B:=B))) (π : ∀ u, Equiv.Perm (B u)) :
    (augmentedFreeThird0134 ((A.relabel π).core i j) (A.relabel π).freeBasicY
      (s.map (Equiv.sigmaCongrRight π).toEmbedding)).rank =
    (augmentedFreeThird0134 (A.core i j) A.freeBasicY s).rank := by
  rw [augmented_freeThird_rank_readback0134,augmented_freeThird_rank_readback0134]
  rw [core_span_orbit0134]
  have hslot :
      (s.map (Equiv.sigmaCongrRight π).toEmbedding).sup
        (fun l => ((freeThirdColumn0134 (J:=J) ((A.relabel π).freeBasicY l)).range).map
          (Submodule.span K (Set.range (A.core i j))).mkQ) =
      s.sup (fun l => ((freeThirdColumn0134 (J:=J) (A.freeBasicY l)).range).map
          (Submodule.span K (Set.range (A.core i j))).mkQ) := by
    rw [Finset.sup_map]
    apply Finset.sup_congr rfl
    intro l _
    change ((freeThirdColumn0134 (J:=J)
        ((A.relabel π).freeBasicY (Equiv.sigmaCongrRight π l))).range).map _ =
      ((freeThirdColumn0134 (J:=J) (A.freeBasicY l)).range).map _
    rw [free_basic_y_orbit0134]
  rw [hslot]

end RectangularH3.X2
#print axioms RectangularH3.X2.free_basic_read_original0134
#print axioms RectangularH3.X2.augmented_full_free_rank_orbit0134
