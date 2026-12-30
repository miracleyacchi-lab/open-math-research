import FBV4DistinctPair1AuxCoordsV2_2039

/- SOURCE ONLY. Derive the finite slot-zero conditions from the literal
auxiliary source X/Y products in distinct pair1. The physical PB/PT
moment weight is exactly a group sum of actual marked X times actual
ordinary source Y. Receiver private-A owner1 legality and disjoint tail
projection are verified separately against original local template. No
arbitrary quotient row choices or rank evaluation. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {K : Type*} [Field K]

/-- Actual coordinate projection of the six-dimensional receiver
quotient onto its literal A axes. -/
theorem dp1QAxisInjective2039 (b : DP1B2039) : Function.Injective (dp1QAxis2039 b) := by
  intro i j eq
  apply Fin.ext
  have h:=congrArg Fin.val eq
  have hi0:=i.isLt
  have hj0:=j.isLt
  by_cases hi:i.val<4 <;> by_cases hj:j.val<4
  · simp only [dp1QAxis2039,dif_pos hi,dif_pos hj] at h
    omega
  · simp only [dp1QAxis2039,dif_pos hi,dif_neg hj,dp1TailAxis2039] at h
    omega
  · simp only [dp1QAxis2039,dif_neg hi,dif_pos hj,dp1TailAxis2039] at h
    omega
  · simp only [dp1QAxis2039,dif_neg hi,dif_neg hj,dp1TailAxis2039] at h
    omega

/-- Evaluation of actual A coordinates against a quotient functional. -/
def dp1RowDot2039 (b : DP1B2039) (x : DP1A2039→K) (u : DP1QCoord2039→K) : K :=
  ∑ j:DP1QCoord2039,x (dp1QAxis2039 b j)*u j

theorem dp1RowDotBasis2039 (b : DP1B2039) (s : DP1Slot2039) (u : DP1QCoord2039→K) :
    dp1RowDot2039 b (dp1ABasis2039 (dp1SlotAxis2039 b s)) u = u (dp1SlotCoord2039 s) := by
  rw [← dp1QAxisSlot2039 b s]
  unfold dp1RowDot2039 dp1ABasis2039
  rw [Finset.sum_eq_single (dp1SlotCoord2039 s)]
  · simp
  · intro j _ ne
    have hne:dp1QAxis2039 b j≠dp1QAxis2039 b (dp1SlotCoord2039 s):=
      fun eq=>ne (dp1QAxisInjective2039 b eq)
    simp [hne]
  · simp

/-- Marked e1 disappears from every actual receiver quotient; the
remaining actual group mark sum reads exactly four marked coordinates. -/
theorem dp1RowDotMarkSum2039 (b : DP1B2039) (u : DP1QCoord2039→K) :
    dp1RowDot2039 b dp1MarkSum2039 u=u 0+u 1+u 2+u 3 := by
  have hs : (Fin.succ (2:Fin 5):DP1QCoord2039)=3:=by decide +kernel
  fin_cases b <;>
    norm_num [dp1RowDot2039,dp1MarkSum2039,dp1QAxis2039,dp1TailAxis2039,Fin.sum_univ_succ] <;> rw [hs] <;> simp only [add_assoc]

/-- Summing the genuine ordinary source rows within a group gives the
actual marked-sum functional. This is not an extra physical row. -/
theorem dp1RowDotGroupSum2039 (b : DP1B2039) (g : DP1Group2039) (u : DP1QCoord2039→K) :
    (∑ s:DP1Unused2039 g,dp1RowDot2039 b (dp1AuxX2039 b (.inl ⟨g,s⟩)) u)+
      dp1RowDot2039 b (dp1AuxX2039 b (.inr g)) u=dp1RowDot2039 b dp1MarkSum2039 u := by
  unfold dp1RowDot2039
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,← add_mul,dp1AuxGroupSum2039]

/-- For a literal marked source axis, the projected private correction
weight is sum of the ACTUAL source-factor products over one group. -/
def dp1AuxGroupMoment2039 (b : DP1B2039) (alpha : DP1Label2039→K)
    (g : DP1Group2039) (i : DP1A2039) (c : DP1Color2039) : K :=
  (∑ s:DP1Unused2039 g,
    dp1AuxX2039 b (.inl ⟨g,s⟩) i * dp1AuxY2039 alpha (.inl ⟨g,s⟩) ⟨c.val+1,by omega⟩)+
  dp1AuxX2039 b (.inr g) i * dp1AuxY2039 alpha (.inr g) ⟨c.val+1,by omega⟩

theorem dp1AuxGroupMomentRead2039 (b : DP1B2039) (alpha : DP1Label2039→K)
    (g : DP1Group2039) (i : DP1A2039) (c : DP1Color2039) (lo:1≤i.val) (hi:i.val≤5) :
    dp1AuxGroupMoment2039 b alpha g i c=if dp1Color2039 g=c then 1 else 0 := by
  let q:K:=if dp1Color2039 g=c then 1 else 0
  have hleaf (s:DP1Unused2039 g):
      dp1AuxY2039 alpha (.inl ⟨g,s⟩) ⟨c.val+1,by omega⟩=q:=by
    exact dp1AuxYOrd2039 alpha (.inl ⟨g,s⟩) c
  have hleader:dp1AuxY2039 alpha (.inr g) ⟨c.val+1,by omega⟩=q:=by
    exact dp1AuxYOrd2039 alpha (.inr g) c
  have hsum:(∑ s:DP1Unused2039 g,dp1AuxX2039 b (.inl ⟨g,s⟩) i *
      dp1AuxY2039 alpha (.inl ⟨g,s⟩) ⟨c.val+1,by omega⟩)=
      ∑ s:DP1Unused2039 g,dp1AuxX2039 b (.inl ⟨g,s⟩) i*q:=by
    apply Finset.sum_congr rfl
    intro s _
    rw [hleaf]
  change (∑ s:DP1Unused2039 g,dp1AuxX2039 b (.inl ⟨g,s⟩) i *
      dp1AuxY2039 alpha (.inl ⟨g,s⟩) ⟨c.val+1,by omega⟩)+
      dp1AuxX2039 b (.inr g) i*dp1AuxY2039 alpha (.inr g) ⟨c.val+1,by omega⟩=q
  rw [hsum,hleader,←Finset.sum_mul,←add_mul,dp1AuxGroupMarkSum2039 b g i lo hi,one_mul]

/-- Slots0..2 use real private B at marked owner e2,e3,e4; slots3..4
read real private A at owner1 and receiver f0 through distinct tail axes. -/
def dp1SourceMomentAxis2039 (s : DP1Slot2039) : DP1A2039 :=
  if h:s.val<3 then ⟨2+s.val,by omega⟩ else 1

theorem dp1SourceMomentAxisMarked2039 (s : DP1Slot2039) :
    1≤(dp1SourceMomentAxis2039 s).val ∧ (dp1SourceMomentAxis2039 s).val≤5 := by
  fin_cases s <;> decide +kernel

/-- Exact auxiliary q=6 column injectivity from the actual O equations
and actual private product moments. This is one literal source sample;
full original polynomial-open and J/receiver/common chart assembly remain. -/
theorem dp1AuxPhysicalQ6Zero2039 (b : DP1B2039) (alpha : DP1Label2039→K)
    (u : DP1Group2039→DP1QCoord2039→K)
    (ordinary : ∀ l,dp1RowDot2039 b (dp1AuxX2039 b l) (u (dp1GroupOf2039 l))=0)
    (moments : ∀ c : DP1Color2039, ∀ s : DP1Slot2039,
      (∑ g:DP1Group2039,dp1AuxGroupMoment2039 b alpha g (dp1SourceMomentAxis2039 s) c *
        u g (dp1SlotCoord2039 s))=0) : ∀ g j,u g j=0 := by
  classical
  apply dp1Q6Zero2039 u
  · intro g s hs
    have h:=ordinary (.inl ⟨g,⟨s,hs⟩⟩)
    change dp1RowDot2039 b (dp1ABasis2039 (dp1SlotAxis2039 b s)) (u g)=0 at h
    rwa [dp1RowDotBasis2039] at h
  · intro g
    have leafzero : (∑ s:DP1Unused2039 g,
        dp1RowDot2039 b (dp1AuxX2039 b (.inl ⟨g,s⟩)) (u g))=0:=by
      apply Finset.sum_eq_zero
      intro s _
      exact ordinary (.inl ⟨g,s⟩)
    have leaderzero : dp1RowDot2039 b (dp1AuxX2039 b (.inr g)) (u g)=0:=ordinary (.inr g)
    have h:=dp1RowDotGroupSum2039 b g (u g)
    rw [leafzero,leaderzero,zero_add,dp1RowDotMarkSum2039] at h
    exact h.symm
  · intro c s
    have h:=moments c s
    obtain ⟨lo,hi⟩:=dp1SourceMomentAxisMarked2039 s
    have read:(∑ g:DP1Group2039,dp1AuxGroupMoment2039 b alpha g (dp1SourceMomentAxis2039 s) c *
        u g (dp1SlotCoord2039 s))=(∑ g:DP1Group2039,
      if dp1Color2039 g=c then u g (dp1SlotCoord2039 s) else 0):=by
      apply Finset.sum_congr rfl
      intro g _
      rw [dp1AuxGroupMomentRead2039 b alpha g _ c lo hi]
      by_cases eq:dp1Color2039 g=c <;> simp [eq]
    rwa [read] at h

#print axioms dp1QAxisInjective2039
#print axioms dp1RowDotBasis2039
#print axioms dp1RowDotMarkSum2039
#print axioms dp1RowDotGroupSum2039
#print axioms dp1AuxGroupMomentRead2039
#print axioms dp1SourceMomentAxisMarked2039
#print axioms dp1AuxPhysicalQ6Zero2039
end RectangularH3.FBOriginalV24
