import FBV4DistinctPair1ProjectedZeroV2_2039

/- SOURCE ONLY. Direct real projected coefficient matrix. The receiver
physical B coordinates remain f_j here; g_b is used only to read a dual
functional. Actual ordinary B/PB rows in all four f_j directions justify
their g-linear combinations. PA is exactly f0. No fictitious velocity,
no arbitrary conormal/matrix entry. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev DP1D2039 := DP1A2039×DP1B2039
abbrev DP1Rad2039 := DP1ReceiverLabel2039⊕Unit
abbrev DP1Corr2039 := (DP1Label2039×DP1B2039)⊕
  ((DP1Tail2039×DP1B2039)⊕((DP1Mark2039×DP1Color2039×DP1B2039)⊕(DP1Color2039×DP1A2039)))
abbrev DP1ProjRow2039 := DP1Group2039×DP1D2039
abbrev DP1ProjCol2039 := (DP1Group2039×DP1Rad2039)⊕DP1Corr2039

/-- Actual receiver products, mark row fixed (owner1, physical B0). -/
def dp1RadMatrix2039 : Matrix DP1Rad2039 DP1D2039 ℂ
  | .inl q, (a,b)=>dp1ReceiverX2039 q a*dp1ReceiverY2039 q b
  | .inr _, (a,b)=>if a=1 ∧ b=0 then 1 else 0

def dp1GroupCorrection2039 (point:DP1Var2039→ℂ) (h:DP1Corr2039) :
    Matrix DP1Group2039 DP1D2039 ℂ :=
  fun g ab=>match h with
  | .inl (l,b)=>if dp1GroupOf2039 l=g ∧ ab.2=b then dp1XVal2039 point l ab.1 else 0
  | .inr (.inl (t,b))=>if ab.1=0 ∧ ab.2=b then dp1GammaVal2039 point g t else 0
  | .inr (.inr (.inl (i,c,b)))=>if ab.1=dp1MarkLift2039 i ∧ ab.2=b then
      dp1MomentVal2039 point g (dp1MarkLift2039 i) c else 0
  | .inr (.inr (.inr (c,a)))=>if ab.1=a ∧ ab.2=0 then dp1MomentVal2039 point g 1 c else 0

def dp1ProjectedMatrix2039 (point:DP1Var2039→ℂ) :
    Matrix DP1ProjRow2039 DP1ProjCol2039 ℂ
  | (g,d),.inl (g',q)=>if g=g' then dp1RadMatrix2039 q d else 0
  | (g,d),.inr h=>dp1GroupCorrection2039 point h g d

/-- Coordinate read of one ordinary projected radial row. -/
theorem dp1ProjectedRadRead2039 (point:DP1Var2039→ℂ) (z:DP1ProjRow2039→ℂ)
    (g:DP1Group2039) (q:DP1Rad2039):
    (dp1ProjectedMatrix2039 point).transpose.mulVec z (.inl (g,q))=
      ∑ d:DP1D2039,dp1RadMatrix2039 q d*z (g,d):=by
  classical
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,dp1ProjectedMatrix2039,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

/-- Read the true projected row-supported O correction in physical B_j. -/
theorem dp1ProjectedOrdRead2039 (point:DP1Var2039→ℂ) (z:DP1ProjRow2039→ℂ)
    (l:DP1Label2039) (b:DP1B2039):
    (dp1ProjectedMatrix2039 point).transpose.mulVec z (.inr (.inl (l,b)))=
      ∑ a:DP1A2039,dp1XVal2039 point l a*z (dp1GroupOf2039 l,(a,b)):=by
  classical
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,dp1ProjectedMatrix2039,dp1GroupCorrection2039,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (dp1GroupOf2039 l)]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  · intro g _ ne
    simp [Ne.symm ne]
  · simp

/-- Physical single-cell correction read, allowing any actual scalar
weight across groups. This is just expansion of its literal sparse column. -/
theorem dp1ProjectedSingleCellRead2039 (point:DP1Var2039→ℂ) (z:DP1ProjRow2039→ℂ)
    (h:DP1Corr2039) (a:DP1A2039) (b:DP1B2039) (v:DP1Group2039→ℂ)
    (eq:∀ g d,dp1GroupCorrection2039 point h g d=if d.1=a ∧ d.2=b then v g else 0):
    (dp1ProjectedMatrix2039 point).transpose.mulVec z (.inr h)=
      ∑ g:DP1Group2039,v g*z (g,(a,b)):=by
  classical
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,dp1ProjectedMatrix2039,
    Fintype.sum_prod_type,eq]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  · intro i _ ne
    simp [ne]
  · simp

def dp1ZConormal2039 (z:DP1ProjRow2039→ℂ) : DP1Conormal2039 :=
  fun g a b=>∑ j:DP1B2039,dp1ReceiverG2039 b j*z (g,(a,j))

/-- True receiving mark f0=sum g_b. -/
theorem dp1ZConormalSum2039 (z:DP1ProjRow2039→ℂ) (g:DP1Group2039) (a:DP1A2039):
    (∑ b:DP1B2039,dp1ZConormal2039 z g a b)=z (g,(a,0)):=by
  classical
  unfold dp1ZConormal2039
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,Fin.sum_univ_succ]
  simp [dp1ReceiverG2039]

theorem dp1ZConormalNonzeroBasis2039 (z:DP1ProjRow2039→ℂ) (g:DP1Group2039)
    (a:DP1A2039) (b:DP1B2039) (hb:b≠0):
    dp1ZConormal2039 z g a b=z (g,(a,b)):=by
  classical
  simp only [dp1ZConormal2039,dp1ReceiverG2039,if_neg hb]
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

/-- Actual radial ordinary receiver row read in the true basis. -/
theorem dp1ProjectedRadOrd2039 (z:DP1ProjRow2039→ℂ) (g:DP1Group2039)
    (q:DP1ReceiverLabel2039):
    (∑ d:DP1D2039,dp1RadMatrix2039 (.inl q) d*z (g,d))=
      dp1ZConormal2039 z g q.val.2 q.val.1:=by
  classical
  simp only [Fintype.sum_prod_type,dp1RadMatrix2039,dp1ReceiverX2039,dp1ABasis2039,
    dp1ReceiverY2039,dp1ZConormal2039]
  rw [Finset.sum_eq_single q.val.2]
  · simp
  · intro a _ ne
    simp [ne]
  · simp

theorem dp1ProjectedRadMark2039 (z:DP1ProjRow2039→ℂ) (g:DP1Group2039):
    (∑ d:DP1D2039,dp1RadMatrix2039 (.inr ()) d*z (g,d))=z (g,(1,0)):=by
  classical
  simp only [Fintype.sum_prod_type,dp1RadMatrix2039]
  rw [Finset.sum_eq_single (1:DP1A2039)]
  · rw [Finset.sum_eq_single (0:DP1B2039)]
    · simp
    · intro b _ ne
      simp [ne]
    · simp
  · intro a _ ne
    simp [ne]
  · simp

/-- One genuine physical f_j ordinary equation for every j yields its
g_b-basis equation by a literal scalar linear combination. -/
theorem dp1OrdinaryBasisRead2039 (point:DP1Var2039→ℂ) (z:DP1ProjRow2039→ℂ)
    (zero:∀ l:DP1Label2039,∀ j:DP1B2039,
      ∑ a:DP1A2039,dp1XVal2039 point l a*z (dp1GroupOf2039 l,(a,j))=0):
    ∀ l b,∑ a:DP1A2039,dp1XVal2039 point l a*dp1ZConormal2039 z (dp1GroupOf2039 l) a b=0:=by
  intro l b
  simp only [dp1ZConormal2039,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (j:DP1B2039):
      (∑ a:DP1A2039,dp1XVal2039 point l a*(dp1ReceiverG2039 b j*z (dp1GroupOf2039 l,(a,j))))=
        dp1ReceiverG2039 b j*(∑ a:DP1A2039,dp1XVal2039 point l a*z (dp1GroupOf2039 l,(a,j))) :=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl
  simp only [h,zero,mul_zero,Finset.sum_const_zero]

/-- Same real linear combination of the actual four private B directions. -/
theorem dp1PrivateBasisRead2039 (z:DP1ProjRow2039→ℂ) (v:DP1Group2039→ℂ) (a:DP1A2039)
    (zero:∀ j:DP1B2039,∑ g:DP1Group2039,v g*z (g,(a,j))=0):
    ∀ b:DP1B2039,∑ g:DP1Group2039,v g*dp1ZConormal2039 z g a b=0:=by
  intro b
  simp only [dp1ZConormal2039,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (j:DP1B2039):
      (∑ g:DP1Group2039,v g*(dp1ReceiverG2039 b j*z (g,(a,j))))=
        dp1ReceiverG2039 b j*(∑ g:DP1Group2039,v g*z (g,(a,j))) :=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ac_rfl
  simp only [h,zero,mul_zero,Finset.sum_const_zero]

/-- All real projected columns span at the same common physical tuple.
Use the earlier conormal elimination, not a computed rank certificate. -/
theorem dp1ProjectedSurj2039 (point:DP1Var2039→ℂ)
    (rankGamma:Function.Surjective (dp1GammaVal2039 point).mulVec)
    (rankL:∀ b:DP1B2039,Function.Injective ((dp1PolyL2039 b).map (MvPolynomial.eval point)).mulVec):
    Function.Surjective (dp1ProjectedMatrix2039 point).mulVec:=by
  classical
  have inj:Function.Injective (dp1ProjectedMatrix2039 point).transpose.mulVec:=by
    intro x y eq
    let z:DP1ProjRow2039→ℂ:=x-y
    have eqLin:(dp1ProjectedMatrix2039 point).transpose.mulVecLin x=
        (dp1ProjectedMatrix2039 point).transpose.mulVecLin y:=eq
    have hz:(dp1ProjectedMatrix2039 point).transpose.mulVec z=0:=by
      change (dp1ProjectedMatrix2039 point).transpose.mulVecLin (x-y)=0
      rw [map_sub,eqLin,sub_self]
    have rad:∀ g (q:DP1ReceiverLabel2039),dp1ZConormal2039 z g q.val.2 q.val.1=0:=by
      intro g q
      have h:=congrFun hz (.inl (g,.inl q))
      rw [dp1ProjectedRadRead2039,dp1ProjectedRadOrd2039] at h
      exact h
    have mark:∀g,∑ b:DP1B2039,dp1ZConormal2039 z g 1 b=0:=by
      intro g
      have h:=congrFun hz (.inl (g,.inr ()))
      rw [dp1ProjectedRadRead2039,dp1ProjectedRadMark2039] at h
      rwa [dp1ZConormalSum2039]
    have ord:∀ l j,∑ a:DP1A2039,dp1XVal2039 point l a*z (dp1GroupOf2039 l,(a,j))=0:=by
      intro l j
      have h:=congrFun hz (.inr (.inl (l,j)))
      rw [dp1ProjectedOrdRead2039] at h
      exact h
    have gamma:∀ t j,∑ g:DP1Group2039,dp1GammaVal2039 point g t*z (g,(0,j))=0:=by
      intro t j
      let h:DP1Corr2039:=.inr (.inl (t,j))
      have h0:=congrFun hz (.inr h)
      rw [dp1ProjectedSingleCellRead2039 point z h 0 j (fun g=>dp1GammaVal2039 point g t) (by intro g d;rfl)] at h0
      exact h0
    have PB:∀ (i:DP1Mark2039) (c:DP1Color2039) (j:DP1B2039),∑ g:DP1Group2039,
        dp1MomentVal2039 point g (dp1MarkLift2039 i) c*z (g,(dp1MarkLift2039 i,j))=0:=by
      intro i c j
      let h:DP1Corr2039:=.inr (.inr (.inl (i,c,j)))
      have h0:=congrFun hz (.inr h)
      rw [dp1ProjectedSingleCellRead2039 point z h (dp1MarkLift2039 i) j
        (fun g=>dp1MomentVal2039 point g (dp1MarkLift2039 i) c) (by intro g d;rfl)] at h0
      exact h0
    have PA:∀ (c:DP1Color2039) (a:DP1A2039),∑ g:DP1Group2039,
        dp1MomentVal2039 point g 1 c*(∑ b:DP1B2039,dp1ZConormal2039 z g a b)=0:=by
      intro c a
      let h:DP1Corr2039:=.inr (.inr (.inr (c,a)))
      have h0:=congrFun hz (.inr h)
      rw [dp1ProjectedSingleCellRead2039 point z h a 0 (fun g=>dp1MomentVal2039 point g 1 c)
        (by intro g d;rfl)] at h0
      simpa only [dp1ZConormalSum2039,Pi.zero_apply] using h0
    have vzero:=dp1ProjectedConormalZero2039 point (dp1ZConormal2039 z) rankGamma rankL rad mark
      (dp1OrdinaryBasisRead2039 point z ord)
      (fun t=>dp1PrivateBasisRead2039 z (fun g=>dp1GammaVal2039 point g t) 0 (gamma t))
      (fun i c=>dp1PrivateBasisRead2039 z (fun g=>dp1MomentVal2039 point g (dp1MarkLift2039 i) c)
        (dp1MarkLift2039 i) (PB i c)) PA
    funext q
    rcases q with ⟨g,a,b⟩
    have zz:z (g,(a,b))=0:=by
      by_cases hb:b=0
      · rw [hb,←dp1ZConormalSum2039 z g a]
        simp [vzero]
      · rw [←dp1ZConormalNonzeroBasis2039 z g a b hb]
        exact vzero g a b
    change x (g,(a,b))-y (g,(a,b))=0 at zz
    exact sub_eq_zero.mp zz
  have sur:=fbDistinctTransposeSurjOfInj2039 (dp1ProjectedMatrix2039 point).transpose inj
  simpa only [Matrix.transpose_transpose] using sur

#print axioms dp1ProjectedRadRead2039
#print axioms dp1ProjectedOrdRead2039
#print axioms dp1ProjectedSingleCellRead2039
#print axioms dp1ZConormalSum2039
#print axioms dp1ZConormalNonzeroBasis2039
#print axioms dp1ProjectedRadOrd2039
#print axioms dp1ProjectedRadMark2039
#print axioms dp1OrdinaryBasisRead2039
#print axioms dp1PrivateBasisRead2039
#print axioms dp1ProjectedSurj2039
end
end RectangularH3.FBOriginalV24
