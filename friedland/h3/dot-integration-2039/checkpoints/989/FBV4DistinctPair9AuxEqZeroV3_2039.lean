import FBV4DistinctPair9AuxCoordsV2_2039

/- Source-only exact real group auxiliary equations for pair9. Dependent true receiver quotient; no rank sampling. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {K : Type*} [Field K]

def dp9RowDot2039 (b:DP9B2039) (x:DP9A2039→K) (u:DP9QCoord2039 b→K):K:=
  ∑j:DP9QCoord2039 b,x (dp9QAxis2039 b j)*u j

theorem dp9RowDotBasis2039 (b:DP9B2039) (j:DP9QCoord2039 b)
    (u:DP9QCoord2039 b→K):
    dp9RowDot2039 b (dp9ABasis2039 (dp9QAxis2039 b j)) u=u j:=by
  unfold dp9RowDot2039 dp9ABasis2039
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    have hne:dp9QAxis2039 b i≠dp9QAxis2039 b j:=
      fun eq=>ne (dp9QAxisInjective2039 b i j eq)
    simp [hne]
  · simp

theorem dp9RowDotGroupSum2039 (b:DP9B2039) (g:DP9Group2039)
    (u:DP9QCoord2039 b→K):
    (∑ s:DP9Unused2039 g,dp9RowDot2039 b (dp9AuxX2039 b (.inl ⟨g,s⟩)) u)+
      dp9RowDot2039 b (dp9AuxX2039 b (.inr g)) u=
      dp9RowDot2039 b (dp9MarkSum2039 b g) u:=by
  unfold dp9RowDot2039
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_mul,←add_mul,dp9AuxGroupSum2039]
def dp9AuxGroupMoment2039 (b : DP9B2039) (alpha : DP9Label2039→K)
    (g : DP9Group2039) (i : DP9A2039) (c : DP9Color2039) : K :=
  (∑ s:DP9Unused2039 g,
    dp9AuxX2039 b (.inl ⟨g,s⟩) i * dp9AuxY2039 alpha (.inl ⟨g,s⟩) ⟨c.val+1,by omega⟩)+
  dp9AuxX2039 b (.inr g) i * dp9AuxY2039 alpha (.inr g) ⟨c.val+1,by omega⟩

theorem dp9AuxGroupMomentRead2039 (b : DP9B2039) (alpha : DP9Label2039→K)
    (g : DP9Group2039) (i : DP9A2039) (c : DP9Color2039):
    dp9AuxGroupMoment2039 b alpha g i c=
      if dp9Color2039 g=c then dp9MarkSum2039 b g i else 0 := by
  let q:K:=if dp9Color2039 g=c then 1 else 0
  have hleaf (s:DP9Unused2039 g):
      dp9AuxY2039 alpha (.inl ⟨g,s⟩) ⟨c.val+1,by omega⟩=q:=by
    exact dp9AuxYOrd2039 alpha (.inl ⟨g,s⟩) c
  have hleader:dp9AuxY2039 alpha (.inr g) ⟨c.val+1,by omega⟩=q:=by
    exact dp9AuxYOrd2039 alpha (.inr g) c
  have hsum:(∑ s:DP9Unused2039 g,dp9AuxX2039 b (.inl ⟨g,s⟩) i *
      dp9AuxY2039 alpha (.inl ⟨g,s⟩) ⟨c.val+1,by omega⟩)=
      ∑ s:DP9Unused2039 g,dp9AuxX2039 b (.inl ⟨g,s⟩) i*q:=by
    apply Finset.sum_congr rfl
    intro s _
    rw [hleaf]
  unfold dp9AuxGroupMoment2039
  rw [hsum,hleader,←Finset.sum_mul,←add_mul,dp9AuxGroupSum2039]
  by_cases he:dp9Color2039 g=c <;> simp [q,he]
def dp9QMarkEmb2039 (b:DP9B2039):Fin 4↪DP9QCoord2039 b:=
  Fin.castLEEmb (by omega)

theorem dp9QMarkAxisRead2039 (b:DP9B2039) (s:Fin 4):
    (dp9QAxis2039 b (dp9QMarkEmb2039 b s)).val=2+s.val:=by
  have h:(dp9QMarkEmb2039 b s).val<4:=s.isLt
  have eq:dp9QAxis2039 b (dp9QMarkEmb2039 b s)=⟨2+s.val,by have hs:=s.isLt;omega⟩:=by
    unfold dp9QAxis2039
    exact dif_pos h
  exact congrArg Fin.val eq

theorem dp9QNonmarkTail2039 (b:DP9B2039) (j:DP9QCoord2039 b)
    (outside:∀s:Fin 4,dp9QMarkEmb2039 b s≠j):6≤(dp9QAxis2039 b j).val:=by
  have h:¬j.val<4:=by
    intro hj
    exact outside ⟨j.val,hj⟩ (Fin.ext rfl)
  unfold dp9QAxis2039
  rw [dif_neg h]
  change 6 ≤ (if b=0 then 6+(j.val-4) else 7+2*b.val+(j.val-4))
  split <;> omega

theorem dp9RowDotMarkSum2039 (b:DP9B2039) (g:DP9Group2039)
    (u:DP9QCoord2039 b→K):
    dp9RowDot2039 b (dp9MarkSum2039 b g) u=
      dp9AuxLambda2039 b g*(∑s:Fin 4,u (dp9QMarkEmb2039 b s)):=by
  classical
  let T:Finset (DP9QCoord2039 b):=Finset.univ.image (dp9QMarkEmb2039 b)
  calc
    _=∑j∈T,dp9MarkSum2039 b g (dp9QAxis2039 b j)*u j:=by
      unfold dp9RowDot2039
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have no:∀s:Fin 4,dp9QMarkEmb2039 b s≠j:=by
        intro s eq
        exact hj (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,eq⟩)
      have tail:=dp9QNonmarkTail2039 b j no
      unfold dp9MarkSum2039
      rw [if_neg (show (dp9QAxis2039 b j).val≠1 by omega),
        if_neg (show ¬(2≤(dp9QAxis2039 b j).val ∧ (dp9QAxis2039 b j).val≤5) by omega),zero_mul]
    _=∑s:Fin 4,dp9MarkSum2039 b g (dp9QAxis2039 b (dp9QMarkEmb2039 b s))*u (dp9QMarkEmb2039 b s):=by
      unfold T
      rw [Finset.sum_image]
      exact fun i _ j _ h=>(dp9QMarkEmb2039 b).injective h
    _=_:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      unfold dp9MarkSum2039
      rw [dp9QMarkAxisRead2039,if_neg (show 2+s.val≠1 by omega),
        if_pos (show 2≤2+s.val ∧ 2+s.val≤5 by omega)]

#print axioms dp9RowDotBasis2039
#print axioms dp9RowDotGroupSum2039
#print axioms dp9AuxGroupMomentRead2039
#print axioms dp9QMarkAxisRead2039
#print axioms dp9QNonmarkTail2039
#print axioms dp9RowDotMarkSum2039
end RectangularH3.FBOriginalV24


/- Source-only exact Q6/Q7 actual auxiliary vanishing. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section

theorem dp9SumFour2039 (f:Fin 4→ℂ):(∑i:Fin 4,f i)=f 0+f 1+f 2+f 3:=by
  have h : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide +kernel
  norm_num [Fin.sum_univ_succ, h] <;> ring

theorem dp9AuxMomentEq2039 (b:DP9B2039) (alpha:DP9Label2039→ℂ)
    (u:DP9Group2039→DP9QCoord2039 b→ℂ)
    (c:DP9Color2039) (s:DP9MomentSlot2039 b):
    (∑g:DP9Group2039,dp9AuxGroupMoment2039 b alpha g (dp9SourceMomentAxis2039 b s) c*
      u g (dp9SlotCoord2039 b s))=
    ∑g:DP9Group2039,if dp9Color2039 g=c then
      dp9MarkSum2039 b g (dp9SourceMomentAxis2039 b s)*u g (dp9SlotCoord2039 b s) else 0:=by
  classical
  apply Finset.sum_congr rfl
  intro g _
  rw [dp9AuxGroupMomentRead2039]
  by_cases h:dp9Color2039 g=c <;> simp [h]

theorem dp9AuxOrdMarkBalance2039 (b:DP9B2039) (u:DP9Group2039→DP9QCoord2039 b→ℂ)
    (ordinary:∀l,dp9RowDot2039 b (dp9AuxX2039 b l) (u (dp9GroupOf2039 l))=0)
    (g:DP9Group2039):
    dp9AuxLambda2039 b g*(u g (dp9QMarkEmb2039 b 0)+u g (dp9QMarkEmb2039 b 1)+
      u g (dp9QMarkEmb2039 b 2)+u g (dp9QMarkEmb2039 b 3))=0:=by
  have leafzero:(∑s:DP9Unused2039 g,
      dp9RowDot2039 b (dp9AuxX2039 b (.inl ⟨g,s⟩)) (u g))=0:=by
    apply Finset.sum_eq_zero
    intro s _
    exact ordinary (.inl ⟨g,s⟩)
  have leaderzero:dp9RowDot2039 b (dp9AuxX2039 b (.inr g)) (u g)=0:=ordinary (.inr g)
  have h:=dp9RowDotGroupSum2039 b g (u g)
  rw [leafzero,leaderzero,zero_add,dp9RowDotMarkSum2039,dp9SumFour2039] at h
  exact h.symm

namespace DP9Q6B1
local notation "B6" => (1:DP9B2039)

theorem slot_read:∀s:DP9Slot2039,dp9SlotCoord2039 B6 s=dp9Q6SlotCoord2039 s:=by
  have hv : ∀s:DP9Slot2039,(dp9SlotCoord2039 B6 s).val=(dp9Q6SlotCoord2039 s).val:=by
    decide +kernel
  intro s
  exact Fin.ext (hv s)
theorem owner_marked:∀s:DP9Slot2039,
    1≤(dp9SourceMomentAxis2039 B6 s).val ∧ (dp9SourceMomentAxis2039 B6 s).val≤5:=by
  decide +kernel

theorem beta_read (g:DP9Group2039) (s:DP9Slot2039):
    dp9MarkSum2039 (K:=ℂ) B6 g (dp9SourceMomentAxis2039 B6 s)=1:=by
  have h:=owner_marked s
  unfold dp9MarkSum2039
  by_cases he:(dp9SourceMomentAxis2039 B6 s).val=1
  · rw [if_pos he]
  · rw [if_neg he,if_pos (show 2≤(dp9SourceMomentAxis2039 B6 s).val ∧
        (dp9SourceMomentAxis2039 B6 s).val≤5 by omega)]
    simp [dp9AuxLambda2039]

theorem auxPhysicalZero (alpha:DP9Label2039→ℂ)
    (u:DP9Group2039→DP9QCoord2039 B6→ℂ)
    (ordinary:∀l,dp9RowDot2039 B6 (dp9AuxX2039 B6 l) (u (dp9GroupOf2039 l))=0)
    (moments:∀c (s:DP9MomentSlot2039 B6),∑g:DP9Group2039,
      dp9AuxGroupMoment2039 B6 alpha g (dp9SourceMomentAxis2039 B6 s) c*
        u g (dp9SlotCoord2039 B6 s)=0):∀g j,u g j=0:=by
  classical
  apply dp9Q6Zero2039 u
  · intro g s hs
    have h:=ordinary (.inl ⟨g,⟨s,hs⟩⟩)
    have eq:dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩=dp9Q6SlotCoord2039 s:=by
      apply Fin.ext
      exact dp9AuxCoordQ6Read2039 B6 ⟨g,⟨s,hs⟩⟩ (by decide)
    change dp9RowDot2039 B6 (dp9ABasis2039 (dp9QAxis2039 B6
      (dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩))) (u g)=0 at h
    have hz := (dp9RowDotBasis2039 B6 (dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩) (u g)).symm.trans h
    exact (congrArg (u g) eq).symm.trans hz
  · intro g
    have h:=dp9AuxOrdMarkBalance2039 B6 u ordinary g
    have one:dp9AuxLambda2039 (K:=ℂ) B6 g=1:=by simp [dp9AuxLambda2039]
    rw [one,one_mul] at h
    exact h
  · intro c s
    let t : DP9MomentSlot2039 B6 := s
    have hz := (dp9AuxMomentEq2039 B6 alpha u c t).symm.trans (moments c t)
    have hs : dp9SlotCoord2039 B6 t=(dp9Q6SlotCoord2039 s : DP9QCoord2039 B6):=slot_read s
    calc
      _ = ∑g:DP9Group2039,if dp9Color2039 g=c then
          dp9MarkSum2039 B6 g (dp9SourceMomentAxis2039 B6 t)*u g (dp9SlotCoord2039 B6 t) else 0:=by
        apply Finset.sum_congr rfl
        intro g _
        by_cases hc:dp9Color2039 g=c
        · have hb : dp9MarkSum2039 (K:=ℂ) B6 g (dp9SourceMomentAxis2039 B6 t)=1:=beta_read g s
          simp only [if_pos hc,hb,one_mul]
          exact (congrArg (u g) hs).symm
        · simp only [if_neg hc]
      _=0:=hz
end DP9Q6B1

namespace DP9Q6B2
local notation "B6" => (2:DP9B2039)

theorem slot_read:∀s:DP9Slot2039,dp9SlotCoord2039 B6 s=dp9Q6SlotCoord2039 s:=by
  have hv : ∀s:DP9Slot2039,(dp9SlotCoord2039 B6 s).val=(dp9Q6SlotCoord2039 s).val:=by
    decide +kernel
  intro s
  exact Fin.ext (hv s)
theorem owner_marked:∀s:DP9Slot2039,
    1≤(dp9SourceMomentAxis2039 B6 s).val ∧ (dp9SourceMomentAxis2039 B6 s).val≤5:=by
  decide +kernel

theorem beta_read (g:DP9Group2039) (s:DP9Slot2039):
    dp9MarkSum2039 (K:=ℂ) B6 g (dp9SourceMomentAxis2039 B6 s)=1:=by
  have h:=owner_marked s
  unfold dp9MarkSum2039
  by_cases he:(dp9SourceMomentAxis2039 B6 s).val=1
  · rw [if_pos he]
  · rw [if_neg he,if_pos (show 2≤(dp9SourceMomentAxis2039 B6 s).val ∧
        (dp9SourceMomentAxis2039 B6 s).val≤5 by omega)]
    simp [dp9AuxLambda2039]

theorem auxPhysicalZero (alpha:DP9Label2039→ℂ)
    (u:DP9Group2039→DP9QCoord2039 B6→ℂ)
    (ordinary:∀l,dp9RowDot2039 B6 (dp9AuxX2039 B6 l) (u (dp9GroupOf2039 l))=0)
    (moments:∀c (s:DP9MomentSlot2039 B6),∑g:DP9Group2039,
      dp9AuxGroupMoment2039 B6 alpha g (dp9SourceMomentAxis2039 B6 s) c*
        u g (dp9SlotCoord2039 B6 s)=0):∀g j,u g j=0:=by
  classical
  apply dp9Q6Zero2039 u
  · intro g s hs
    have h:=ordinary (.inl ⟨g,⟨s,hs⟩⟩)
    have eq:dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩=dp9Q6SlotCoord2039 s:=by
      apply Fin.ext
      exact dp9AuxCoordQ6Read2039 B6 ⟨g,⟨s,hs⟩⟩ (by decide)
    change dp9RowDot2039 B6 (dp9ABasis2039 (dp9QAxis2039 B6
      (dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩))) (u g)=0 at h
    have hz := (dp9RowDotBasis2039 B6 (dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩) (u g)).symm.trans h
    exact (congrArg (u g) eq).symm.trans hz
  · intro g
    have h:=dp9AuxOrdMarkBalance2039 B6 u ordinary g
    have one:dp9AuxLambda2039 (K:=ℂ) B6 g=1:=by simp [dp9AuxLambda2039]
    rw [one,one_mul] at h
    exact h
  · intro c s
    let t : DP9MomentSlot2039 B6 := s
    have hz := (dp9AuxMomentEq2039 B6 alpha u c t).symm.trans (moments c t)
    have hs : dp9SlotCoord2039 B6 t=(dp9Q6SlotCoord2039 s : DP9QCoord2039 B6):=slot_read s
    calc
      _ = ∑g:DP9Group2039,if dp9Color2039 g=c then
          dp9MarkSum2039 B6 g (dp9SourceMomentAxis2039 B6 t)*u g (dp9SlotCoord2039 B6 t) else 0:=by
        apply Finset.sum_congr rfl
        intro g _
        by_cases hc:dp9Color2039 g=c
        · have hb : dp9MarkSum2039 (K:=ℂ) B6 g (dp9SourceMomentAxis2039 B6 t)=1:=beta_read g s
          simp only [if_pos hc,hb,one_mul]
          exact (congrArg (u g) hs).symm
        · simp only [if_neg hc]
      _=0:=hz
end DP9Q6B2

namespace DP9Q6B3
local notation "B6" => (3:DP9B2039)

theorem slot_read:∀s:DP9Slot2039,dp9SlotCoord2039 B6 s=dp9Q6SlotCoord2039 s:=by
  have hv : ∀s:DP9Slot2039,(dp9SlotCoord2039 B6 s).val=(dp9Q6SlotCoord2039 s).val:=by
    decide +kernel
  intro s
  exact Fin.ext (hv s)
theorem owner_marked:∀s:DP9Slot2039,
    1≤(dp9SourceMomentAxis2039 B6 s).val ∧ (dp9SourceMomentAxis2039 B6 s).val≤5:=by
  decide +kernel

theorem beta_read (g:DP9Group2039) (s:DP9Slot2039):
    dp9MarkSum2039 (K:=ℂ) B6 g (dp9SourceMomentAxis2039 B6 s)=1:=by
  have h:=owner_marked s
  unfold dp9MarkSum2039
  by_cases he:(dp9SourceMomentAxis2039 B6 s).val=1
  · rw [if_pos he]
  · rw [if_neg he,if_pos (show 2≤(dp9SourceMomentAxis2039 B6 s).val ∧
        (dp9SourceMomentAxis2039 B6 s).val≤5 by omega)]
    simp [dp9AuxLambda2039]

theorem auxPhysicalZero (alpha:DP9Label2039→ℂ)
    (u:DP9Group2039→DP9QCoord2039 B6→ℂ)
    (ordinary:∀l,dp9RowDot2039 B6 (dp9AuxX2039 B6 l) (u (dp9GroupOf2039 l))=0)
    (moments:∀c (s:DP9MomentSlot2039 B6),∑g:DP9Group2039,
      dp9AuxGroupMoment2039 B6 alpha g (dp9SourceMomentAxis2039 B6 s) c*
        u g (dp9SlotCoord2039 B6 s)=0):∀g j,u g j=0:=by
  classical
  apply dp9Q6Zero2039 u
  · intro g s hs
    have h:=ordinary (.inl ⟨g,⟨s,hs⟩⟩)
    have eq:dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩=dp9Q6SlotCoord2039 s:=by
      apply Fin.ext
      exact dp9AuxCoordQ6Read2039 B6 ⟨g,⟨s,hs⟩⟩ (by decide)
    change dp9RowDot2039 B6 (dp9ABasis2039 (dp9QAxis2039 B6
      (dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩))) (u g)=0 at h
    have hz := (dp9RowDotBasis2039 B6 (dp9AuxRowCoord2039 B6 ⟨g,⟨s,hs⟩⟩) (u g)).symm.trans h
    exact (congrArg (u g) eq).symm.trans hz
  · intro g
    have h:=dp9AuxOrdMarkBalance2039 B6 u ordinary g
    have one:dp9AuxLambda2039 (K:=ℂ) B6 g=1:=by simp [dp9AuxLambda2039]
    rw [one,one_mul] at h
    exact h
  · intro c s
    let t : DP9MomentSlot2039 B6 := s
    have hz := (dp9AuxMomentEq2039 B6 alpha u c t).symm.trans (moments c t)
    have hs : dp9SlotCoord2039 B6 t=(dp9Q6SlotCoord2039 s : DP9QCoord2039 B6):=slot_read s
    calc
      _ = ∑g:DP9Group2039,if dp9Color2039 g=c then
          dp9MarkSum2039 B6 g (dp9SourceMomentAxis2039 B6 t)*u g (dp9SlotCoord2039 B6 t) else 0:=by
        apply Finset.sum_congr rfl
        intro g _
        by_cases hc:dp9Color2039 g=c
        · have hb : dp9MarkSum2039 (K:=ℂ) B6 g (dp9SourceMomentAxis2039 B6 t)=1:=beta_read g s
          simp only [if_pos hc,hb,one_mul]
          exact (congrArg (u g) hs).symm
        · simp only [if_neg hc]
      _=0:=hz
end DP9Q6B3

def dp9Q7PBSlot2039 (s:Fin 3):DP9MomentSlot2039 0:=⟨s.val,by change s.val<9;omega⟩
def dp9Q7PTSlot2039 (s:Fin 3):DP9MomentSlot2039 0:=⟨s.val+3,by change s.val+3<9;omega⟩
def dp9Q7PMSlot2039 (s:Fin 3):DP9MomentSlot2039 0:=⟨s.val+6,by change s.val+6<9;omega⟩

theorem dp9Q7PBRead2039 : ∀s:Fin 3,
    dp9SlotCoord2039 0 (dp9Q7PBSlot2039 s)=dp9MarkCoord2039 s ∧
    (dp9SourceMomentAxis2039 0 (dp9Q7PBSlot2039 s)).val=2+s.val:=by
  have hv : ∀s:Fin 3,(dp9SlotCoord2039 0 (dp9Q7PBSlot2039 s)).val=(dp9MarkCoord2039 s).val ∧
      (dp9SourceMomentAxis2039 0 (dp9Q7PBSlot2039 s)).val=2+s.val:=by
    decide +kernel
  intro s
  exact ⟨Fin.ext (hv s).1,(hv s).2⟩

theorem dp9Q7PTRead2039 : ∀s:Fin 3,
    dp9SlotCoord2039 0 (dp9Q7PTSlot2039 s)=dp9TailCoord2039 s ∧
    (dp9SourceMomentAxis2039 0 (dp9Q7PTSlot2039 s)).val=1:=by
  have hv : ∀s:Fin 3,(dp9SlotCoord2039 0 (dp9Q7PTSlot2039 s)).val=(dp9TailCoord2039 s).val ∧
      (dp9SourceMomentAxis2039 0 (dp9Q7PTSlot2039 s)).val=1:=by
    decide +kernel
  intro s
  exact ⟨Fin.ext (hv s).1,(hv s).2⟩

theorem dp9Q7PMRead2039 : ∀s:Fin 3,
    dp9SlotCoord2039 0 (dp9Q7PMSlot2039 s)=dp9MarkCoord2039 s ∧
    (dp9SourceMomentAxis2039 0 (dp9Q7PMSlot2039 s)).val=1:=by
  have hv : ∀s:Fin 3,(dp9SlotCoord2039 0 (dp9Q7PMSlot2039 s)).val=(dp9MarkCoord2039 s).val ∧
      (dp9SourceMomentAxis2039 0 (dp9Q7PMSlot2039 s)).val=1:=by
    decide +kernel
  intro s
  exact ⟨Fin.ext (hv s).1,(hv s).2⟩

theorem dp9Q7BetaPB2039 (g:DP9Group2039) (s:Fin 3):
    dp9MarkSum2039 (K:=ℂ) 0 g (dp9SourceMomentAxis2039 0 (dp9Q7PBSlot2039 s))=
      dp9Lambda2039 g:=by
  have he:dp9MarkSum2039 (K:=ℂ) 0 g (dp9SourceMomentAxis2039 0 (dp9Q7PBSlot2039 s))=
      dp9AuxLambda2039 (K:=ℂ) 0 g:=by
    rw [dp9MarkSum2039,(dp9Q7PBRead2039 s).2,if_neg (show 2+s.val≠1 by omega),
      if_pos (show 2≤2+s.val ∧ 2+s.val≤5 by omega)]
  exact he.trans (by rfl)

theorem dp9Q7BetaPT2039 (g:DP9Group2039) (s:Fin 3):
    dp9MarkSum2039 (K:=ℂ) 0 g (dp9SourceMomentAxis2039 0 (dp9Q7PTSlot2039 s))=1:=by
  rw [dp9MarkSum2039,(dp9Q7PTRead2039 s).2,if_pos rfl]

theorem dp9Q7BetaPM2039 (g:DP9Group2039) (s:Fin 3):
    dp9MarkSum2039 (K:=ℂ) 0 g (dp9SourceMomentAxis2039 0 (dp9Q7PMSlot2039 s))=1:=by
  rw [dp9MarkSum2039,(dp9Q7PMRead2039 s).2,if_pos rfl]

theorem dp9LambdaNeZero2039 (g:DP9Group2039):dp9Lambda2039 g≠0:=by
  rcases g with ⟨c,k⟩
  fin_cases k <;> norm_num [dp9Lambda2039,Fin.ext_iff]

theorem dp9AuxPhysicalQ7Zero2039 (alpha:DP9Label2039→ℂ)
    (u:DP9Group2039→DP9QCoord2039 0→ℂ)
    (ordinary:∀l,dp9RowDot2039 0 (dp9AuxX2039 0 l) (u (dp9GroupOf2039 l))=0)
    (moments:∀c (s:DP9MomentSlot2039 0),∑g:DP9Group2039,
      dp9AuxGroupMoment2039 0 alpha g (dp9SourceMomentAxis2039 0 s) c*
        u g (dp9SlotCoord2039 0 s)=0):∀g j,u g j=0:=by
  classical
  apply dp9Q7Zero2039 u
  · intro g j hj
    obtain ⟨s,hs⟩:=dp9Q7CoordCover2039 g j hj
    have h:=ordinary (.inl ⟨g,s⟩)
    change dp9RowDot2039 0 (dp9ABasis2039 (dp9QAxis2039 0
      (dp9AuxRowCoord2039 0 ⟨g,s⟩))) (u g)=0 at h
    have hz := (dp9RowDotBasis2039 0 (dp9AuxRowCoord2039 0 ⟨g,s⟩) (u g)).symm.trans h
    have he : dp9AuxRowCoord2039 0 ⟨g,s⟩=(j : DP9QCoord2039 0):=by
      apply Fin.ext
      exact (congrArg Fin.val (dp9AuxCoordQ7Read2039 ⟨g,s⟩)).trans (congrArg Fin.val hs)
    exact (congrArg (u g) he).symm.trans hz
  · intro g
    have h:=dp9AuxOrdMarkBalance2039 0 u ordinary g
    change dp9Lambda2039 g*(u g 0+u g 1+u g 2+u g 3)=0 at h
    exact (mul_eq_zero.mp h).resolve_left (dp9LambdaNeZero2039 g)
  · intro c s
    have h:=moments c (dp9Q7PTSlot2039 s)
    rw [dp9AuxMomentEq2039] at h
    simp only [dp9Q7BetaPT2039,(dp9Q7PTRead2039 s).1,one_mul] at h
    exact h
  · intro c s
    have h:=moments c (dp9Q7PMSlot2039 s)
    rw [dp9AuxMomentEq2039] at h
    simp only [dp9Q7BetaPM2039,(dp9Q7PMRead2039 s).1,one_mul] at h
    exact h
  · intro c s
    have h:=moments c (dp9Q7PBSlot2039 s)
    rw [dp9AuxMomentEq2039] at h
    simp only [dp9Q7BetaPB2039,(dp9Q7PBRead2039 s).1] at h
    exact h

theorem dp9AuxPhysicalQZero2039 (b:DP9B2039) (alpha:DP9Label2039→ℂ)
    (u:DP9Group2039→DP9QCoord2039 b→ℂ)
    (ordinary:∀l,dp9RowDot2039 b (dp9AuxX2039 b l) (u (dp9GroupOf2039 l))=0)
    (moments:∀c (s:DP9MomentSlot2039 b),∑g:DP9Group2039,
      dp9AuxGroupMoment2039 b alpha g (dp9SourceMomentAxis2039 b s) c*
        u g (dp9SlotCoord2039 b s)=0):∀g j,u g j=0:=by
  fin_cases b
  · exact dp9AuxPhysicalQ7Zero2039 alpha u ordinary moments
  · exact DP9Q6B1.auxPhysicalZero alpha u ordinary moments
  · exact DP9Q6B2.auxPhysicalZero alpha u ordinary moments
  · exact DP9Q6B3.auxPhysicalZero alpha u ordinary moments

#print axioms dp9SumFour2039
#print axioms dp9AuxMomentEq2039
#print axioms dp9AuxOrdMarkBalance2039
#print axioms DP9Q6B1.auxPhysicalZero
#print axioms DP9Q6B2.auxPhysicalZero
#print axioms DP9Q6B3.auxPhysicalZero
#print axioms dp9Q7PBRead2039
#print axioms dp9Q7PTRead2039
#print axioms dp9Q7PMRead2039
#print axioms dp9AuxPhysicalQ7Zero2039
#print axioms dp9AuxPhysicalQZero2039
end
end RectangularH3.FBOriginalV24
