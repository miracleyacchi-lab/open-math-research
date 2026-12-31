import FBV4DistinctPair9AuxCoords2039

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
  unfold dp9TailAxis2039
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
