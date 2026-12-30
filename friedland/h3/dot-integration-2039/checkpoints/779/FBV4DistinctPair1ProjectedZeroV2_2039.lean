import FBV4DistinctPair1PolyRankV3_2039
import Mathlib.Tactic.LinearCombination

/- SOURCE ONLY. Exact projected conormal elimination in the actual receiver
g0,g1,g2,g3 basis. Premises are the literal radial, ordinary B and permitted
private B/A equations, not arbitrary quotient entries. This eliminates the
group conormal at the SAME actual common tuple, before lifting via the
accepted grouped ambient interpolation theorem. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev DP1Conormal2039 := DP1Group2039→DP1A2039→DP1B2039→ℂ

def dp1XVal2039 (point:DP1Var2039→ℂ) (l:DP1Label2039) (a:DP1A2039):ℂ :=
  MvPolynomial.eval point (dp1PolyX2039 l a)
def dp1YVal2039 (point:DP1Var2039→ℂ) (l:DP1Label2039) (b:DP1B2039):ℂ :=
  MvPolynomial.eval point (dp1PolyY2039 l b)
def dp1GammaVal2039 (point:DP1Var2039→ℂ) : Matrix DP1Group2039 DP1Tail2039 ℂ :=
  dp1PolyGamma2039.map (MvPolynomial.eval point)
def dp1MomentVal2039 (point:DP1Var2039→ℂ) (g:DP1Group2039) (i:DP1A2039) (c:DP1Color2039):ℂ :=
  MvPolynomial.eval point (dp1PolyMoment2039 g i c)

/-- Only finite coordinate partition, not matrix tests. -/
theorem dp1RadialOrQ2039 : ∀ (a:DP1A2039) (b:DP1B2039),
    a=0 ∨ (a=1 ∧ b=0) ∨ (∃ j:DP1QCoord2039,dp1QAxis2039 b j=a) ∨
      (∃ q:DP1ReceiverLabel2039,q.val=(b,a)):=by
  decide +kernel

theorem dp1Owner1Radials2039 :
    ∀ b:DP1B2039,b≠0→∃ q:DP1ReceiverLabel2039,q.val=(b,1):=by
  decide +kernel

theorem dp1OtherTailNotQ2039 : ∀ (b b':DP1B2039) (j:Fin 2),
    b≠b'→∀ k:DP1QCoord2039,dp1QAxis2039 b' k≠dp1TailAxis2039 b j:=by
  decide +kernel

/-- The true gamma matrix of private tail x marked B products kills the
receiver-owner0 conormal at every group and B basis coordinate. -/
theorem dp1GammaConormalZero2039 (point:DP1Var2039→ℂ)
    (V:DP1Conormal2039) (rank:Function.Surjective (dp1GammaVal2039 point).mulVec)
    (gamma:∀ t:DP1Tail2039,∀ b:DP1B2039,∑ g:DP1Group2039,
      dp1GammaVal2039 point g t*V g 0 b=0):∀ g b,V g 0 b=0:=by
  have inj:Function.Injective (dp1GammaVal2039 point).transpose.mulVec:=by
    apply fbDistinctInjOfTransposeSurj2039
    simpa only [Matrix.transpose_transpose] using rank
  intro g b
  have h:(dp1GammaVal2039 point).transpose.mulVec (fun g=>V g 0 b)=
      (dp1GammaVal2039 point).transpose.mulVec (0:DP1Group2039→ℂ):=by
    funext t
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
    exact gamma t b
  exact congrFun (inj h) g

theorem dp1RadialConormalSupport2039 (V:DP1Conormal2039)
    (zero0:∀ g b,V g 0 b=0)
    (radial:∀ g:DP1Group2039,∀ q:DP1ReceiverLabel2039,V g q.val.2 q.val.1=0)
    (marked:∀ g:DP1Group2039,∑ b:DP1B2039,V g 1 b=0):
    ∀ g a b,(∀ j:DP1QCoord2039,dp1QAxis2039 b j≠a)→V g a b=0:=by
  classical
  have own1:∀ g b,V g 1 b=0:=by
    intro g b
    by_cases hb:b=0
    · subst b
      have h:=marked g
      rw [Finset.sum_eq_single (0:DP1B2039)] at h
      · exact h
      · intro j _ ne
        obtain ⟨q,hq⟩:=dp1Owner1Radials2039 j ne
        have hz:=radial g q
        rw [hq] at hz
        exact hz
      · simp
    · obtain ⟨q,hq⟩:=dp1Owner1Radials2039 b hb
      have h:=radial g q
      rwa [hq] at h
  intro g a b no
  rcases dp1RadialOrQ2039 a b with h|h|⟨j,hj⟩|⟨q,hq⟩
  · subst a
    exact zero0 g b
  · rw [h.1]
    exact own1 g b
  · exact False.elim (no j hj)
  · have h:=radial g q
    rwa [hq] at h

/-- The ordinary B row sum reduces to its genuine six coordinate
restriction; the other physical coordinates have actually vanished. -/
theorem dp1OrdinaryRestrict2039 (point:DP1Var2039→ℂ) (V:DP1Conormal2039)
    (support:∀ g a b,(∀ j:DP1QCoord2039,dp1QAxis2039 b j≠a)→V g a b=0)
    (ordinary:∀ l:DP1Label2039,∀ b:DP1B2039,∑ a:DP1A2039,
      dp1XVal2039 point l a*V (dp1GroupOf2039 l) a b=0):
    ∀ l b,∑ j:DP1QCoord2039,dp1XVal2039 point l (dp1QAxis2039 b j)*
      V (dp1GroupOf2039 l) (dp1QAxis2039 b j) b=0:=by
  classical
  intro l b
  let Q:Finset DP1A2039:=Finset.univ.image (dp1QAxis2039 b)
  have eq:(∑ a∈Q,dp1XVal2039 point l a*V (dp1GroupOf2039 l) a b)=
      ∑ j:DP1QCoord2039,dp1XVal2039 point l (dp1QAxis2039 b j)*
        V (dp1GroupOf2039 l) (dp1QAxis2039 b j) b:=by
    unfold Q
    rw [Finset.sum_image]
    exact fun i _ j _ h=>dp1QAxisInjective2039 b h
  rw [←eq,Finset.sum_subset (Finset.subset_univ Q)]
  · exact ordinary l b
  · intro a _ ha
    have hn:∀ j:DP1QCoord2039,dp1QAxis2039 b j≠a:=by
      intro j hj
      apply ha
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ j,hj⟩
    rw [support _ a b hn,mul_zero]

/-- Read one actual PA row on its genuine unique receiver-tail coordinate.
PA was ONLY owner1; f0=sum b g_b, but all other b coordinates here vanish
by radial support, so this really isolates that b, not an invented A row. -/
theorem dp1PrivateATailRestrict2039 (point:DP1Var2039→ℂ) (V:DP1Conormal2039)
    (support:∀ g a b,(∀ j:DP1QCoord2039,dp1QAxis2039 b j≠a)→V g a b=0)
    (privateA:∀ (c:DP1Color2039) (a:DP1A2039),∑ g:DP1Group2039,
      dp1MomentVal2039 point g 1 c*(∑ b:DP1B2039,V g a b)=0):
    ∀ c b t,∑ g:DP1Group2039,dp1MomentVal2039 point g 1 c*
      V g (dp1TailAxis2039 b t) b=0:=by
  classical
  intro c b t
  have h:=privateA c (dp1TailAxis2039 b t)
  have e(g:DP1Group2039):(∑ b':DP1B2039,V g (dp1TailAxis2039 b t) b')=
      V g (dp1TailAxis2039 b t) b:=by
    rw [Finset.sum_eq_single b]
    · intro b' _ ne
      exact support g _ b' (dp1OtherTailNotQ2039 b b' t (Ne.symm ne))
    · simp
  simpa only [e] using h

/-- A literal evaluated L_b ordinary equation (not only auxiliary). -/
theorem dp1PolyLOrdRead2039 (point:DP1Var2039→ℂ) (b:DP1B2039)
    (z:DP1DualCol2039→ℂ) (l:DP1Label2039):
    ((dp1PolyL2039 b).map (MvPolynomial.eval point)).mulVec z (.inl l)=
       ∑ j:DP1QCoord2039,dp1XVal2039 point l (dp1QAxis2039 b j)*z (dp1GroupOf2039 l,j):=by
  classical
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,dp1PolyL2039,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (dp1GroupOf2039 l)]
  · simp [dp1XVal2039]
  · intro g _ ne
    simp [Ne.symm ne]
  · simp

theorem dp1PolyLMomentRead2039 (point:DP1Var2039→ℂ) (b:DP1B2039)
    (z:DP1DualCol2039→ℂ) (c:DP1Color2039) (s:DP1Slot2039):
    ((dp1PolyL2039 b).map (MvPolynomial.eval point)).mulVec z (.inr (c,s))=
      ∑ g:DP1Group2039,dp1MomentVal2039 point g (dp1SourceMomentAxis2039 s) c*
        z (g,dp1SlotCoord2039 s):=by
  classical
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,dp1PolyL2039,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (dp1SlotCoord2039 s)]
  · simp [dp1MomentVal2039]
  · intro j _ ne
    simp [ne]
  · simp

/-- Exact literal physical projected conormal vanishes. At the common
tuple gamma and four real L_b are rank-full; no independent generic
projected map assumption. PB only true marked source owners, PA only actual
receiver-owner1. No ordinary A direction is present in this distinct type. -/
theorem dp1ProjectedConormalZero2039 (point:DP1Var2039→ℂ) (V:DP1Conormal2039)
    (rankGamma:Function.Surjective (dp1GammaVal2039 point).mulVec)
    (rankL:∀ b:DP1B2039,Function.Injective ((dp1PolyL2039 b).map (MvPolynomial.eval point)).mulVec)
    (radial:∀ g:DP1Group2039,∀ q:DP1ReceiverLabel2039,V g q.val.2 q.val.1=0)
    (marked:∀ g:DP1Group2039,∑ b:DP1B2039,V g 1 b=0)
    (ordinary:∀ l:DP1Label2039,∀ b:DP1B2039,∑ a:DP1A2039,
      dp1XVal2039 point l a*V (dp1GroupOf2039 l) a b=0)
    (gamma:∀ t:DP1Tail2039,∀ b:DP1B2039,∑ g:DP1Group2039,
      dp1GammaVal2039 point g t*V g 0 b=0)
    (privateB:∀ (i:DP1Mark2039) (c:DP1Color2039) (b:DP1B2039),
      ∑ g:DP1Group2039,dp1MomentVal2039 point g (dp1MarkLift2039 i) c*
        V g (dp1MarkLift2039 i) b=0)
    (privateA:∀ (c:DP1Color2039) (a:DP1A2039),∑ g:DP1Group2039,
      dp1MomentVal2039 point g 1 c*(∑ b:DP1B2039,V g a b)=0):
    ∀ g a b,V g a b=0:=by
  classical
  have z0:=dp1GammaConormalZero2039 point V rankGamma gamma
  have support:=dp1RadialConormalSupport2039 V z0 radial marked
  have O:=dp1OrdinaryRestrict2039 point V support ordinary
  have PT:=dp1PrivateATailRestrict2039 point V support privateA
  have allQ:∀ g b j,V g (dp1QAxis2039 b j) b=0:=by
    intro g b j
    let z:DP1DualCol2039→ℂ:=fun p=>V p.1 (dp1QAxis2039 b p.2) b
    have hz:((dp1PolyL2039 b).map (MvPolynomial.eval point)).mulVec z=0:=by
      funext i
      rcases i with l|⟨c,s⟩
      · rw [dp1PolyLOrdRead2039]
        exact O l b
      · rw [dp1PolyLMomentRead2039]
        fin_cases s
        · exact privateB 2 c b
        · exact privateB 3 c b
        · exact privateB 4 c b
        · exact PT c b 0
        · exact PT c b 1
    have eq:((dp1PolyL2039 b).map (MvPolynomial.eval point)).mulVec z=
        ((dp1PolyL2039 b).map (MvPolynomial.eval point)).mulVec (0:DP1DualCol2039→ℂ):=by
      rw [hz,Matrix.mulVec_zero]
    exact congrFun (rankL b eq) (g,j)
  intro g a b
  by_cases h:∃ j:DP1QCoord2039,dp1QAxis2039 b j=a
  · obtain ⟨j,hj⟩:=h
    rw [←hj]
    exact allQ g b j
  · exact support g a b (fun j hj=>h ⟨j,hj⟩)

#print axioms dp1RadialOrQ2039
#print axioms dp1Owner1Radials2039
#print axioms dp1OtherTailNotQ2039
#print axioms dp1GammaConormalZero2039
#print axioms dp1RadialConormalSupport2039
#print axioms dp1OrdinaryRestrict2039
#print axioms dp1PrivateATailRestrict2039
#print axioms dp1PolyLOrdRead2039
#print axioms dp1PolyLMomentRead2039
#print axioms dp1ProjectedConormalZero2039
end
end RectangularH3.FBOriginalV24
