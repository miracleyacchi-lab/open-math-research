import FAV24OwnerRawPlanV152039
import FAV24SeatEmbeddingPermutation2039

open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

/-- The original actual seat injection's load is precisely the standard
padded weight at the conjugate seat. In particular the direct integer
assignment never adds extra geometric rows. -/
theorem paddedWeight_actualAssignment2039 {p ell : ℕ}
    (standard desired : Fin p↪Fin ell) (w : Fin p→ℕ)
    (pi : Equiv.Perm (Fin ell))
    (hpi : ∀u,pi.symm (standard u)=desired u) (s : Fin ell) :
    paddedWeight2039 standard w (pi s)=∑u:Fin p,if desired u=s then w u else 0 := by
  classical
  by_cases h:pi s∈Set.range standard
  · obtain ⟨u,hu⟩ := h
    have hu' : desired u=s := by
      rw [←hpi u,hu,Equiv.symm_apply_apply]
    have hread : paddedWeight2039 standard w (pi s)=w u := by
      rw [←hu]
      exact standard.injective.extend_apply _ _ _
    rw [hread]
    symm
    rw [Finset.sum_eq_single u]
    · simp [hu']
    · intro v _ ne
      have hv:desired v≠s := fun e=>ne (desired.injective (e.trans hu'.symm))
      simp [hv]
    · simp
  · have hread : paddedWeight2039 standard w (pi s)=0 :=
      Function.extend_apply' _ _ _ h
    rw [hread]
    symm
    apply Finset.sum_eq_zero
    intro u _
    have hu : desired u≠s := by
      intro eq
      apply h
      refine ⟨u,?_⟩
      have eq' := congrArg pi ((hpi u).trans eq)
      rw [pi.apply_symm_apply] at eq'
      exact eq'
    simp [hu]

namespace RawOwnerPlan2039
variable {a b r : ℕ} (P : RawOwnerPlan2039 a b r)

/-- Direct original per-seat integer plan; no conservative balancing
margin is assumed. The assignment is an injection for each actual
packet, and every actual cell's weighted load is checked literally.
All exterior-label/signed capacity conditions are retained. -/
structure RawDirectReceiverGate (c : ℕ) (g : Fin a) where
  fixedBound : P.M g+P.M (P.prev g)≤c
  sizes : ∀i,P.K g≤P.M i
  fit : ∀h:P.Active g,P.groupSize h.val≤P.ell c g
  maxArm : ℕ
  weightCap : ∀h:P.Active g,∀u,P.rawArms g h.val u≤maxArm
  assign : ∀h:P.Active g,Fin (P.groupSize h.val)↪Fin (P.ell c g)
  cap : ∀s,(∑h:P.Active g,∑u:Fin (P.groupSize h.val),
    if assign h u=s then 1+P.rawArms g h.val u else 0)≤P.K g
  enough : P.K g*P.ell c g≤r-P.M g-P.M (P.prev g)+
    ∑h:P.Active g,∑u,P.rawArms g h.val u

def packingDirect {c : ℕ} {g : Fin a} (U : P.RawDirectReceiverGate c g) :
    P.system.ReceiverPacking c g where
  t:=a-2
  seq:=P.pathEquiv g
  predecessor:=P.pathFirst g
  nextOnPath:=P.pathEdge g
  fixedBound:=U.fixedBound
  ngb:=P.ownerBound g
  sizes:=fun i=>⟨U.sizes _,P.ownerBound _⟩
  active:=P.active g
  groupAway:=P.activeAway g
  allSent:=P.activeAllSent g
  fit:=U.fit
  maxArm:=U.maxArm
  weightCap:=P.actualCap U.weightCap
  paid:=by
    right
    have hperm : ∀h:P.Active g,∃pi:Equiv.Perm (Fin (P.ell c g)),
        ∀u,pi.symm (Fin.castLEEmb (U.fit h) u)=U.assign h u :=
      fun h=>seatEmbeddingPermutation2039 (U.fit h) _ _
    choose pi hpi using hperm
    refine ⟨pi,?_⟩
    intro s
    change Fin (P.ell c g) at s
    change (∑h:P.Active g,paddedWeight2039 (Fin.castLEEmb (U.fit h))
      (P.system.groupWeight g h.val) (pi h s))≤P.K g
    have eq : (∑h:P.Active g,paddedWeight2039 (Fin.castLEEmb (U.fit h))
        (P.system.groupWeight g h.val) (pi h s))=
        ∑h:P.Active g,∑u:Fin (P.groupSize h.val),
          if U.assign h u=s then 1+P.rawArms g h.val u else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      calc
        _ = ∑u:Fin (P.groupSize h.val),if U.assign h u=s then P.system.groupWeight g h.val u else 0 :=
          paddedWeight_actualAssignment2039 _ (U.assign h) _ _ (hpi h) s
        _ = _ := by
          apply Finset.sum_congr rfl
          intro u _
          exact congrArg (fun n:ℕ=>if U.assign h u=s then 1+n else 0) (P.rawArms_actual g h.val u)
    exact le_trans (le_of_eq eq) (U.cap s)
  enough:=P.actualEnough c g U.enough

/-- Same genuine physical grid theorem, but a direct exact integer
seat assignment is accepted in place of the sufficient spread margin. -/
theorem grid_of_direct_owner_plan (c : ℕ) (ok : ∀g,P.RawDirectReceiverGate c g) :
    GridSpan a b c r :=
  P.system.grid_of_receiver_packings c (fun g=>P.packingDirect (ok g))

end RawOwnerPlan2039
#print axioms paddedWeight_actualAssignment2039
#print axioms RawOwnerPlan2039.grid_of_direct_owner_plan
end
end RectangularH3.FA2039S
