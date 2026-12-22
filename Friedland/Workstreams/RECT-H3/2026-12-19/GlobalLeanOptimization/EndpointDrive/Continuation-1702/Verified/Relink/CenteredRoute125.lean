import CenteredTrace124

/-! Backward frontier for CENTERED. The hypotheses at the end of this
module are finite label, pivot, occupancy and support data only, not
algebraic rank or common-point hypotheses. -/
namespace RectangularH3.Centered
open Packet Matrix
noncomputable section
variable {a b c r e k m s : ℕ} {L : Motion a r} {g : Fin a} {R : Receiver L b c g}

def initial (R : Receiver L b c g) (e : ℕ) (O : Fin m ↪ Fin r) (U : Fin s ↪ Fin r) :
    Table R e where
  size := s
  U := U
  frozen := fun j => j ∈ Set.range O ∨ j ∈ Set.range U
  fixed := fun i => .inr (Set.mem_range_self i)
  p := fun _ => 0
  tag := fun _ => Fin.elim0
  paid := fun _ => False

def kept (O : Fin m ↪ Fin r) (U : Fin s ↪ Fin r)
    (Q : Matrix (Fin b) (Fin (b-m)) ℂ) (y : ListOf r b) : Prop :=
  QuotientSplit (labels y O) Q ∧ farRank (labels y U * Q)

theorem start (R : Receiver L b c g) (e : ℕ) (O : Fin m ↪ Fin r) (U : Fin s ↪ Fin r)
    (disj : ∀ i j, O i ≠ U j) (mb : m ≤ b) (sb : s ≤ b) :
    ∃ Q, Nonempty (Witness (initial R e O U) Q (kept O U Q)) := by
  obtain ⟨o,ho⟩ := (raw_rank_chart mb).ex
  obtain ⟨Q,hq⟩ := quotient_split _ ho
  have hz := pull_projected (0 : Matrix (Fin s) (Fin b) ℂ) 1 Q
    (by rw [Matrix.one_mul]; exact hq.lifted) (A := farRank) (far_chart s (b-m))
  obtain ⟨u,hu,far⟩ := ((raw_rank_chart sb).pair hz).ex
  rw [atFibre,Matrix.mul_one,zero_add] at far
  obtain ⟨y₀,hy₀,_⟩ := write_block 0 O (middleMatrix o)
  obtain ⟨y,hy,hkeep⟩ := write_block y₀ U (middleMatrix u)
  have hy' : labels y O = middleMatrix o := by
    rw [←hy₀]; ext i j
    exact congrFun (hkeep _ (fun ⟨k,hk⟩ => disj i k hk.symm)) j
  refine ⟨Q,⟨⟨y,?_,?_,fun _ => 0,?_,?_⟩⟩⟩
  · change Function.Surjective (labels y U).mulVec
    rwa [hy]
  · change farRank (labels y U * Q)
    rwa [hy]
  · intro _ v
    exact ⟨0,funext fun j => Fin.elim0 j⟩
  intro z hagree
  have zo : labels z O = labels y O := by
    ext i j
    exact congrFun (hagree _ (.inl (Set.mem_range_self i))) j
  have zu : labels z U = labels y U := by
    ext i j
    exact congrFun (hagree _ (.inr (Set.mem_range_self i))) j
  refine ⟨?_,fun _ i => Fin.elim0 i,fun _ h => h.elim⟩
  unfold kept
  rw [zo,zu,hy',hy]
  exact ⟨hq,far⟩

/-- The last permutation is just the enumeration of the k filled rows
of each slot, not a matrix witness. -/
structure Plan (R : Receiver L b c g) where
  m : ℕ
  s : ℕ
  t : ℕ
  O : Fin m ↪ Fin r
  U : Fin s ↪ Fin r
  disj : ∀ i j, O i ≠ U j
  mb : m ≤ b
  sb : s ≤ b
  width : b-m ≤ s
  head : Fin t ↪ Fin r
  ct : t ≤ c
  left : ∀ i j, R.hasKey (.inl (O i),.inr j)
  right : ∀ i, (∀ j, R.hasKey (.inr j,.inl (head i))) ∨
    (∀ j, R.hasKey (.inl (U j),.inl (head i)))
  final : Table R (c-t)
  trace : Reach (b-m) (initial R (c-t) O U) final
  paid : ∀ h, final.paid h
  order : ∀ j, Fin (b-m) ≃ Fin (final.p j)
  external : ∀ i j l, head i ≠ final.tag j l
  consistent : ∀ j l j' l', final.tag j l = final.tag j' l' → j = j'

namespace Plan
variable (p : Plan R)

include p in
theorem slot_seed : Nonempty (SlotSeed R) := by
  obtain ⟨Q,⟨w₀⟩⟩ := start R (c-p.t) p.O p.U p.disj p.mb p.sb
  obtain ⟨w⟩ := w₀.extend p.trace
  obtain ⟨⟨hq,hfar⟩,orig,ready⟩ := w.stable w.y (fun _ _ => rfl)
  let tag (q : Fin (c-p.t) × Fin (b-p.m)) := p.final.tag q.1 (p.order q.1 q.2)
  let H (j : Fin (c-p.t)) : Matrix (Fin (b-p.m)) (Fin b) ℂ :=
    (w.rows j).submatrix (p.order j) id
  refine ⟨⟨w.y,(fun h => ready h (p.paid h)),p.m,p.t,p.O,p.head,p.ct,Q,hq,p.left,?_,
    tag,(fun i j => p.external i _ _),
    (fun _ _ h => p.consistent _ _ _ _ h),H,
    (fun j l => orig j (p.order j l)),?_⟩⟩
  · intro i
    rcases p.right i with hi | hi
    · exact .inl hi
    exact .inr ⟨p.s,p.U,hi,Matrix.vecMul_surjective_iff_exists_left_inverse.mpr (hfar p.width)⟩
  intro j
  apply Matrix.vecMul_surjective_iff_isUnit.mpr
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨u,hu⟩ := w.rank j (v ∘ (p.order j).symm)
  refine ⟨u,?_⟩
  funext i
  have hh := congrFun hu (p.order j i)
  rw [Function.comp_apply,Equiv.symm_apply_apply] at hh
  exact hh

end Plan

theorem grid_of_finite_plans (L : Motion a r) (R : ∀ g, Receiver L b c g)
    (p : ∀ g, Plan (R g)) : GridSpan a b c r :=
  grid_of_local_slots L R (fun g => Classical.choice (p g).slot_seed)

#print axioms start
#print axioms Plan.slot_seed
#print axioms grid_of_finite_plans
end
end RectangularH3.Centered
