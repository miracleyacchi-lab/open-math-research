import U4TrueTangentFullRankOverAnyExtensionReallyProducesTheOriginalComplexAndBoundedGridWitnessDec27
namespace RectangularH3.PaperPencil
open scoped BigOperators
noncomputable section

/-- The original trilinear dual form evaluated on all three actual axes. -/
def triEval685Dec27 {K : Type}[Field K]{a b c:ℕ}
  (F:Fin a→Fin b→Fin c→K)(x:Fin a→K)(y:Fin b→K)(z:Fin c→K):K :=
 ∑ i:Fin a, ∑ j:Fin b, ∑ k:Fin c,F i j k*x i*y j*z k

theorem triEval685_first_affine_dec27 {K : Type}[Field K]{a b c:ℕ}
  (F:Fin a→Fin b→Fin c→K)(w ξ:Fin a→K)(lam:K)(y:Fin b→K)(z:Fin c→K):
 triEval685Dec27 F (fun i=>w i+lam*ξ i) y z =
   triEval685Dec27 F w y z + lam*triEval685Dec27 F ξ y z := by
  calc
    _ = ∑ i:Fin a,∑ j:Fin b,∑ k:Fin c,
      (F i j k*w i*y j*z k+lam*(F i j k*ξ i*y j*z k)) := by
        unfold triEval685Dec27
        apply Finset.sum_congr rfl;intro i _
        apply Finset.sum_congr rfl;intro j _
        apply Finset.sum_congr rfl;intro k _
        ring
    _ = _ := by simp only [triEval685Dec27,Finset.sum_add_distrib,Finset.mul_sum]

/-- V24 §6.124: the TWO actual tangent-arm equations in one group cancel
its own direction and force one previous-block cross product. No
independent choices of the two mark layouts are permitted. -/
theorem v24_two_genuine_arm_equations_in_one_group_cancel_exactly_the_original_previous_nonzero_direction_dec27
  {K : Type}[Field K]{a b c:ℕ}(F:Fin a→Fin b→Fin c→K)
  (w ξ:Fin a→K)(lam μ:K)(ne:lam≠μ)(y:Fin b→K)(z:Fin c→K)
  (hlam:triEval685Dec27 F (fun i=>w i+lam*ξ i) y z=0)
  (hμ:triEval685Dec27 F (fun i=>w i+μ*ξ i) y z=0):
  triEval685Dec27 F ξ y z=0 := by
  rw [triEval685_first_affine_dec27] at hlam hμ
  have eq : (lam-μ)*triEval685Dec27 F ξ y z=0:=by
    calc _ = (triEval685Dec27 F w y z+lam*triEval685Dec27 F ξ y z) -
              (triEval685Dec27 F w y z+μ*triEval685Dec27 F ξ y z) := by ring
         _ = 0:=by rw [hlam,hμ,sub_zero]
  exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne)

/-- Arbitrary directional form of precisely the same three coordinate
annihilator conditions as the original actual tangent matrix. -/
structure TrueWholeDirectionalAnnihilator685Dec27 {K:Type}[Field K]{a b c r:ℕ}
    (x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(z:Fin r→Fin c→K)
    (F:Fin a→Fin b→Fin c→K):Prop where
  first : ∀ t u,triEval685Dec27 F u (y t) (z t)=0
  second : ∀ t v,triEval685Dec27 F (x t) v (z t)=0
  third : ∀ t w,triEval685Dec27 F (x t) (y t) w=0

theorem v24_original_coordinate_annihilator_reads_every_genuine_arm_direction_dec27
  {K:Type}[Field K]{a b c r:ℕ}
  (x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(z:Fin r→Fin c→K)
  (F:Fin a→Fin b→Fin c→K)
  (h:trueNativeAllTangentAnnihilatorDec27 x y z F):
  TrueWholeDirectionalAnnihilator685Dec27 x y z F := by
  constructor
  · intro t u
    calc triEval685Dec27 F u (y t) (z t)
      = ∑ i:Fin a,u i*(∑ j:Fin b,∑ k:Fin c,F i j k*(y t j*z t k)) := by
          unfold triEval685Dec27
          apply Finset.sum_congr rfl;intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl;intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl;intro k _;ring
     _=0:=by simp [h.1]
  · intro t v
    calc triEval685Dec27 F (x t) v (z t)
       = ∑ j:Fin b,∑ i:Fin a,∑ k:Fin c,F i j k*x t i*v j*z t k:=Finset.sum_comm
     _ = ∑ j:Fin b,v j*(∑i:Fin a,∑k:Fin c,F i j k*(x t i*z t k)):=by
          apply Finset.sum_congr rfl;intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl;intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl;intro k _;ring
     _=0:=by simp [h.2.1]
  · intro t w
    calc triEval685Dec27 F (x t) (y t) w
       = ∑ i:Fin a,∑ k:Fin c,∑ j:Fin b,F i j k*x t i*y t j*w k:=by
          apply Finset.sum_congr rfl;intro i _;exact Finset.sum_comm
     _ = ∑ k:Fin c,∑ i:Fin a,∑ j:Fin b,F i j k*x t i*y t j*w k:=Finset.sum_comm
     _ = ∑ k:Fin c,w k*(∑i:Fin a,∑j:Fin b,F i j k*(x t i*y t j)):=by
          apply Finset.sum_congr rfl;intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl;intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl;intro j _;ring
     _=0:=by simp [h.2.2]

/-- Exact restriction along the first axis partition. -/
def restricted685Dec27 {K:Type}[Field K]{a b c n:ℕ}
  (block:Fin a→Fin n)(q:Fin n)(F:Fin a→Fin b→Fin c→K)
  (i:Fin a)(j:Fin b)(k:Fin c):K :=if block i=q then F i j k else 0

theorem restricted685_move_mask_to_first_direction_dec27
 {K:Type}[Field K]{a b c n:ℕ}(block:Fin a→Fin n)(q:Fin n)
 (F:Fin a→Fin b→Fin c→K)(x:Fin a→K)(y:Fin b→K)(z:Fin c→K):
 triEval685Dec27 (restricted685Dec27 block q F) x y z =
 triEval685Dec27 F (fun i=>if block i=q then x i else 0) y z := by
  unfold triEval685Dec27
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro k _
  by_cases h:block i=q <;> simp [restricted685Dec27,h]

theorem restricted685_preserves_full_direction_when_supported_dec27
 {K:Type}[Field K]{a b c n:ℕ}(block:Fin a→Fin n)(q:Fin n)
 (F:Fin a→Fin b→Fin c→K)(x:Fin a→K)(y:Fin b→K)(z:Fin c→K)
 (support:∀ i,block i≠q→x i=0):
 triEval685Dec27 (restricted685Dec27 block q F) x y z =
 triEval685Dec27 F x y z := by
  rw [restricted685_move_mask_to_first_direction_dec27]
  congr 1;funext i
  by_cases h:block i=q <;> simp [h,support]

/-- Actual finite successive blocks: if each original local annihilator
is killed by its own owner arms, all marked diagonal pairs, and the
two genuine cross arms of its next-block groups, the whole original
tensor annihilator vanishes. The local obligations are explicit and
are NOT claimed here; individual group/rank work must prove them. -/
theorem v24_successive_original_local_blocks_glue_without_any_other_mark_placement_dec27
 {K:Type}[Field K]{a b c n r:ℕ}
 (block:Fin a→Fin n)(owner:Fin r→Fin n)
 (w ξ:Fin r→Fin a→K)(lam:Fin r→K)
 (y:Fin r→Fin b→K)(z:Fin r→Fin c→K)
 (dir:Fin n→Fin a→K)
 (ownSupport:∀ t i,block i≠owner t→w t i=0)
 (prevSupport:∀ t i,(block i).val+1≠(owner t).val→ξ t i=0)
 (dirSupport:∀ q i,block i≠q→dir q i=0)
 (dirRead:∀ t q,(q:ℕ)+1=(owner t).val → ξ t=dir q)
 (same:Fin r→Fin r→Prop)
 (sameOwn:∀ s t,same s t→owner s=owner t)
 (sameW:∀ s t,same s t→w s=w t)
 (distinct:∀ s t,same s t→s≠t→lam s≠lam t)
 (F:Fin a→Fin b→Fin c→K)
 (all:TrueWholeDirectionalAnnihilator685Dec27 (fun t i=>w t i+lam t*ξ t i) y z F)
 (local : ∀ q (Q:Fin a→Fin b→Fin c→K),
   (∀ i j k,block i≠q→Q i j k=0) →
   (∀ t u,triEval685Dec27 Q u (y t) (z t)=0) →
   (∀ t,owner t=q→∀ v,triEval685Dec27 Q (w t) v (z t)=0) →
   (∀ t,owner t=q→∀ v,triEval685Dec27 Q (w t) (y t) v=0) →
   (∀ s t,same s t→(q:ℕ)+1=(owner s).val→
      triEval685Dec27 Q (dir q) (y t) (z s)=0) →
   ∀ i j k,Q i j k=0) :
 ∀ i j k,F i j k=0 := by
  classical
  have step : ∀ q:Fin n,∀ i j k,restricted685Dec27 block q F i j k=0:=by
    intro q
    refine Fin.strong_induction_on (fun q ih => ?_) q
    ·
      let Q:=restricted685Dec27 block q F
      have prevZero (t:Fin r) (own:owner t=q) (v:Fin b→K)(u:Fin c→K):
          triEval685Dec27 F (ξ t) v u=0:=by
        unfold triEval685Dec27
        apply Finset.sum_eq_zero;intro i _
        apply Finset.sum_eq_zero;intro j _
        apply Finset.sum_eq_zero;intro k _
        by_cases h:(block i).val+1=(owner t).val
        · have lt:block i<q:=by rw [own] at h;omega
          have eq:=ih (block i) lt i j k
          have z0:F i j k=0:=by simpa [restricted685Dec27] using eq
          simp [z0]
        · simp [prevSupport t i h]
      refine local q Q (by intro i j k bad;simp [Q,restricted685Dec27,bad]) ?_ ?_ ?_ ?_
      · intro t u
        rw [show Q=restricted685Dec27 block q F from rfl,restricted685_move_mask_to_first_direction_dec27]
        exact all.first t _
      · intro t own v
        rw [show Q=restricted685Dec27 block q F from rfl,
          restricted685_preserves_full_direction_when_supported_dec27 block q F (w t) v (z t) (by simpa [own] using ownSupport t)]
        have h:=all.second t v
        rw [triEval685_first_affine_dec27,prevZero t own v (z t),mul_zero,add_zero] at h
        exact h
      · intro t own v
        rw [show Q=restricted685Dec27 block q F from rfl,
          restricted685_preserves_full_direction_when_supported_dec27 block q F (w t) (y t) v (by simpa [own] using ownSupport t)]
        have h:=all.third t v
        rw [triEval685_first_affine_dec27,prevZero t own (y t) v,mul_zero,add_zero] at h
        exact h
      · intro s t group next
        rw [show Q=restricted685Dec27 block q F from rfl,
          restricted685_preserves_full_direction_when_supported_dec27 block q F (dir q) (y t) (z s) (dirSupport q)]
        by_cases eq:s=t
        · subst t;exact all.first s (dir q)
        · have hx:=all.second s (y t)
          have hy:=all.third t (z s)
          rw [dirRead s q next] at hx
          have nxt:(q:ℕ)+1=(owner t).val:=by rw [←sameOwn s t group];exact next
          rw [←sameW s t group,dirRead t q nxt] at hy
          exact v24_two_genuine_arm_equations_in_one_group_cancel_exactly_the_original_previous_nonzero_direction_dec27
             F (w s) (dir q) (lam s) (lam t) (distinct s t group eq) (y t) (z s) hx hy
  intro i j k
  exact by simpa [restricted685Dec27] using step (block i) i j k

#print axioms v24_original_coordinate_annihilator_reads_every_genuine_arm_direction_dec27
#print axioms v24_two_genuine_arm_equations_in_one_group_cancel_exactly_the_original_previous_nonzero_direction_dec27
#print axioms v24_successive_original_local_blocks_glue_without_any_other_mark_placement_dec27
end
end RectangularH3.PaperPencil
