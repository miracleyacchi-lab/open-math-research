import FBSingletonGroupProjectionV4

/- Explicit true free source coordinate basis of ker J0 for the singleton
   transfer. The (T−1) common columns are actual chosen free A coordinates;
   the remaining group-difference and leftover columns are separate actual
   free A coordinates. No fictitious duplicate tangent columns. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K G J Z:Type*} [CommRing K]
variable [Fintype G] [Fintype J] [Fintype Z] [DecidableEq G] [DecidableEq J] [DecidableEq Z]

abbrev OtherGroup (G:Type*) (g0:G) := {g:G // g≠g0}
abbrev GroupTailRows (G J Z:Type*) (g0:G) := J⊕((OtherGroup G g0×J)⊕Z)

def groupTailMatrix (g0:G) : Matrix (GroupSourceRows G J Z) (GroupTailRows G J Z g0) K :=
  fun l f=>match l with
  | .inl (g,.inl j)=>match f with
      | .inl t=>if j=t then 1 else 0
      | .inr (.inl (gi,t))=>if g=gi.val ∧ j=t then 1 else 0
      | .inr (.inr _)=>0
  | .inl (g,.inr _)=>match f with
      | .inl _=>-1
      | .inr (.inl (gi,_))=>if g=gi.val then -1 else 0
      | .inr (.inr _)=>0
  | .inr z=>match f with
      | .inr (.inr u)=>if z=u then 1 else 0
      | _=>0

/-- Every true free basis column has zero group sums. -/
theorem groupTail_ann (g0:G) :
    (groupJ0 (K:=K) : Matrix G (GroupSourceRows G J Z) K)*groupTailMatrix (K:=K) (G:=G) (J:=J) (Z:=Z) g0=0 := by
  classical
  ext g f
  change (groupJ0 (K:=K)).mulVec (fun l=>groupTailMatrix (K:=K) (G:=G) (J:=J) (Z:=Z) g0 l f) g=0
  rw [groupJ0_mulVec]
  rcases f with t|(q|z)
  · change (∑ j:J,if j=t then (1:K) else 0)+(-1)=0
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · rcases q with ⟨gi,t⟩
    change (∑ j:J,if g=gi.val ∧ j=t then (1:K) else 0)+(if g=gi.val then -1 else 0)=0
    by_cases eq:g=gi.val
    · have s : (∑ j:J,if g=gi.val ∧ j=t then (1:K) else 0)=1 := by
        rw [Finset.sum_eq_single t]
        · exact if_pos ⟨eq,rfl⟩
        · intro j _ hj; exact if_neg (fun hp=>hj hp.2)
        · simp
      have e:(if g=gi.val then (-1:K) else 0)= -1:=if_pos eq
      exact (congrArg₂ (·+·) s e).trans (by simp)
    · have s : (∑ j:J,if g=gi.val ∧ j=t then (1:K) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact if_neg (fun hp=>eq hp.1)
      have e:(if g=gi.val then (-1:K) else 0)=0:=if_neg eq
      exact (congrArg₂ (·+·) s e).trans (zero_add 0)
  · simp [groupTailMatrix]

/-- Explicit coordinate solving on each true non-last row. -/
theorem groupTail_nonlast (g0 g:G) (j:J) (v:GroupTailRows G J Z g0→K) :
    (groupTailMatrix g0).mulVec v (.inl (g,.inl j)) =
      v (.inl j)+(if h:g≠g0 then v (.inr (.inl (⟨g,h⟩,j))) else 0) := by
  classical
  change (∑ f:GroupTailRows G J Z g0,groupTailMatrix g0 (.inl (g,.inl j)) f*v f)=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have c:(∑ t:J,(if j=t then (1:K) else 0)*v (.inl t))=v (.inl j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ h; simp [Ne.symm h]
    · simp
  simp only [groupTailMatrix,zero_mul,Finset.sum_const_zero,add_zero,c]
  rw [Fintype.sum_prod_type]
  have rest : (∑ gi:OtherGroup G g0, ∑ t:J,(if g=gi.val ∧ j=t then (1:K) else 0)*v (.inr (.inl (gi,t)))) = (if h:g≠g0 then v (.inr (.inl (⟨g,h⟩,j))) else 0) := by
    by_cases h:g=g0
    · have s : (∑ gi:OtherGroup G g0, ∑ t:J,(if g=gi.val ∧ j=t then (1:K) else 0)*v (.inr (.inl (gi,t))))=0 := by
        apply Finset.sum_eq_zero
        intro gi _
        apply Finset.sum_eq_zero
        intro t _
        have ne:g≠gi.val:=fun he=>gi.property (he.symm.trans h)
        have e:(if g=gi.val ∧ j=t then (1:K) else 0)=0:=if_neg (fun hp=>ne hp.1)
        exact (congrArg (fun z:K=>z*v (.inr (.inl (gi,t)))) e).trans (zero_mul _)
      have r : (if h':g≠g0 then v (.inr (.inl (⟨g,h'⟩,j))) else 0)=0 := dif_neg (fun hn:g≠g0=>hn h)
      exact s.trans r.symm
    · have s : (∑ gi:OtherGroup G g0, ∑ t:J,(if g=gi.val ∧ j=t then (1:K) else 0)*v (.inr (.inl (gi,t))))=v (.inr (.inl (⟨g,h⟩,j))) := by
        rw [Finset.sum_eq_single (⟨g,h⟩:OtherGroup G g0)]
        · rw [Finset.sum_eq_single j]
          · have e:(if g=(⟨g,h⟩:OtherGroup G g0).val ∧ j=j then (1:K) else 0)=1:=if_pos ⟨rfl,rfl⟩
            exact (congrArg (fun z:K=>z*v (.inr (.inl (⟨g,h⟩,j)))) e).trans (one_mul _)
          · intro t _ ht
            have e:(if g=(⟨g,h⟩:OtherGroup G g0).val ∧ j=t then (1:K) else 0)=0:=if_neg (fun hp=>ht hp.2.symm)
            exact (congrArg (fun z:K=>z*v (.inr (.inl (⟨g,h⟩,t)))) e).trans (zero_mul _)
          · simp
        · intro gi _ ne
          have hn:g≠gi.val:=fun he=>ne (Subtype.ext he.symm)
          apply Finset.sum_eq_zero
          intro t _
          have e:(if g=gi.val ∧ j=t then (1:K) else 0)=0:=if_neg (fun hp=>hn hp.1)
          exact (congrArg (fun z:K=>z*v (.inr (.inl (gi,t)))) e).trans (zero_mul _)
        · simp
      have r : (if h':g≠g0 then v (.inr (.inl (⟨g,h'⟩,j))) else 0)=v (.inr (.inl (⟨g,h⟩,j))) := dif_pos h
      exact s.trans r.symm
  exact congrArg (fun z:K=>v (.inl j)+z) rest

/-- Leftover labels are true independent free coordinate columns. -/
theorem groupTail_leftover (g0:G) (z:Z) (v:GroupTailRows G J Z g0→K) :
    (groupTailMatrix g0).mulVec v (.inr z)=v (.inr (.inr z)) := by
  classical
  change (∑ f:GroupTailRows G J Z g0,groupTailMatrix g0 (.inr z) f*v f)=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [groupTailMatrix,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single z]
  · simp
  · intro u _ hu; simp [Ne.symm hu]
  · simp

/-- The actual free-source range is all of ker J0, by the displayed exact
    inverse coefficients on common/free group and leftover columns. -/
theorem groupTail_kernel (g0:G) (z:GroupSourceRows G J Z→K)
    (hz:(groupJ0 (K:=K)).mulVec z=0) :
    ∃ v:GroupTailRows G J Z g0→K,(groupTailMatrix g0).mulVec v=z := by
  classical
  let v:GroupTailRows G J Z g0→K:=fun l=>match l with
    | .inl j=>z (.inl (g0,.inl j))
    | .inr (.inl (g,j))=>z (.inl (g.val,.inl j))-z (.inl (g0,.inl j))
    | .inr (.inr u)=>z (.inr u)
  have hn (g:G) (j:J): (groupTailMatrix g0).mulVec v (.inl (g,.inl j))=z (.inl (g,.inl j)) := by
    rw [groupTail_nonlast]
    by_cases h:g=g0
    · subst g; simp [v]
    · simp [v,h]
  have hleft (u:Z):(groupTailMatrix g0).mulVec v (.inr u)=z (.inr u) := by
    rw [groupTail_leftover]
  have hJ:(groupJ0 (K:=K)).mulVec ((groupTailMatrix g0).mulVec v)=0 := by
    rw [Matrix.mulVec_mulVec,groupTail_ann (K:=K) (G:=G) (J:=J) (Z:=Z) g0,Matrix.zero_mulVec]
  refine ⟨v,?_⟩
  funext l
  rcases l with ⟨g,j|u⟩|u
  · exact hn g j
  · cases u
    have h₁:=congrFun hJ g
    have h₂:=congrFun hz g
    rw [groupJ0_mulVec] at h₁ h₂
    simp_rw [hn] at h₁
    exact add_left_cancel (h₁.trans h₂.symm)
  · exact hleft u

#print axioms groupTail_ann
#print axioms groupTail_nonlast
#print axioms groupTail_leftover
#print axioms groupTail_kernel
end RectangularH3.FBOriginalV24
