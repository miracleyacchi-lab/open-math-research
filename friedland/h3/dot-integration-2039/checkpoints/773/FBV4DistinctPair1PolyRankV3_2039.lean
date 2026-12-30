import FBV4DistinctPair1PolyDualV2_2039
import FBCommonPolynomialSurjV3
import Mathlib.Algebra.CharZero.Infinite

/- SOURCE ONLY. Explicit separate witnesses for the two remaining common
polynomial rank gates of actual distinct pair1. This is coordinate identity
and actual affine-tail variation, NOT a modular/numerical rank scan.
The final theorem invokes the already accepted common polynomial lemma on
the two real product matrices and four actual transposed conormal matrices. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-- Original A0-rank color allocation (19 nonleaders in each color). -/
def dp1RankColor2039 (g : DP1Group2039) : DP1Color2039 :=
  if _h:g.val<5 then 0 else if g.val<10 then 1 else 2

def dp1RankOffset2039 (g : DP1Group2039) : Nat :=
  match g.val with
  | 0=>0 | 1=>3 | 2=>7 | 3=>11 | 4=>15
  | 5=>0 | 6=>3 | 7=>7 | 8=>11 | 9=>15
  | 10=>0 | 11=>4 | 12=>9 | _=>14

def dp1RankTailNat2039 (u : DP1Nonleader2039) : Nat :=
  dp1RankOffset2039 u.1+(Finset.univ.filter (fun s:DP1Slot2039=>
    s.val<u.2.val.val ∧ dp1Used2039 u.1 s=false)).card

theorem dp1RankTailBound2039 : ∀ u:DP1Nonleader2039,dp1RankTailNat2039 u<19:=by
  decide +kernel

def dp1RankIndex2039 (u : DP1Nonleader2039) : DP1Free2039 :=
  (⟨dp1RankTailNat2039 u,dp1RankTailBound2039 u⟩,dp1RankColor2039 u.1)

/-- Only a literal bijection of coordinate labels. No rank test. -/
theorem dp1RankIndexUnique2039 :
    ∀ u v:DP1Nonleader2039,dp1RankIndex2039 u=dp1RankIndex2039 v→u=v:=by
  decide +kernel

def dp1RankAFreePoint2039 : DP1Var2039→ℂ
  | .inl (.inl (u,t))=>if (dp1RankIndex2039 u).1=t then 1 else 0
  | .inr (.inr (g,c))=>if dp1RankColor2039 g=c then 1 else 0
  | _=>0

theorem dp1RankAFreeEntry2039 (u:DP1Nonleader2039) (v:DP1Free2039) :
    MvPolynomial.eval dp1RankAFreePoint2039 (dp1PolyAFree2039 u v)=
      if dp1RankIndex2039 u=v then 1 else 0 :=by
  classical
  rcases v with ⟨t,c⟩
  have h:¬(dp1TailLift2039 t).val<6:=by
    change ¬6+t.val<6
    omega
  have eq:(⟨(dp1TailLift2039 t).val-6,by have ht:=t.isLt;change 6+t.val-6<19;omega⟩:DP1Tail2039)=t:=by
    apply Fin.ext
    change 6+t.val-6=t.val
    omega
  simp only [dp1PolyAFree2039,dp1PolyAFull2039,map_mul,dp1PolyYOrd2039,dp1GroupOf2039,
    dp1PolyX2039,dif_neg h,eq,MvPolynomial.eval_X,dp1TailVar2039,dp1ThetaVar2039,dp1RankAFreePoint2039]
  by_cases ht:(dp1RankIndex2039 u).1=t <;> by_cases hc:dp1RankColor2039 u.1=c
  · have hup:dp1RankIndex2039 u=(t,c):=Prod.ext ht hc
    simp [hc,hup]
  · have hn:dp1RankIndex2039 u≠(t,c):=fun eh=>hc (congrArg Prod.snd eh)
    simp [ht,hc,hn]
  · have hn:dp1RankIndex2039 u≠(t,c):=fun eh=>ht (congrArg Prod.fst eh)
    simp [ht,hc,hn]
  · have hn:dp1RankIndex2039 u≠(t,c):=fun eh=>ht (congrArg Prod.fst eh)
    simp [ht,hc,hn]

/-- Physical free-product square matrix has a literal coordinate witness. -/
theorem dp1PolyAFreeWitness2039 :
    ∃ point:DP1Var2039→ℂ,
      Function.Surjective (dp1PolyAFree2039.map (MvPolynomial.eval point)).mulVec:=by
  classical
  refine ⟨dp1RankAFreePoint2039,?_⟩
  intro z
  let x:DP1Free2039→ℂ:=fun v=>∑ u:DP1Nonleader2039,if dp1RankIndex2039 u=v then z u else 0
  refine ⟨x,?_⟩
  funext u
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,dp1RankAFreeEntry2039]
  rw [Finset.sum_eq_single (dp1RankIndex2039 u)]
  · simp only [if_true,one_mul,x]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ ne
      have hne:dp1RankIndex2039 v≠dp1RankIndex2039 u:=fun eq=>ne (dp1RankIndexUnique2039 v u eq)
      simp [hne]
    · simp
  · intro v _ ne
    simp [Ne.symm ne]
  · simp

/-- One actual nonleader seat per group for the gamma witness. -/
def dp1GammaSeat2039 (g:DP1Group2039) : DP1Slot2039 :=
  if g.val=0 ∨ g.val=5 then 2 else if g.val=4 then 1
  else if g.val=9 then 0 else 0

theorem dp1GammaSeatValid2039 : ∀ g:DP1Group2039,dp1Used2039 g (dp1GammaSeat2039 g)=false:=by
  decide +kernel

def dp1GammaIndex2039 (g:DP1Group2039) : DP1Tail2039 := ⟨g.val,by omega⟩
theorem dp1GammaIndexUnique2039 : Function.Injective dp1GammaIndex2039:=by
  intro g h eq
  apply Fin.ext
  exact congrArg (fun x:DP1Tail2039=>x.val) eq

def dp1RankGammaPoint2039 : DP1Var2039→ℂ
  | .inl (.inl (u,t))=>if u.2.val=dp1GammaSeat2039 u.1 ∧ dp1GammaIndex2039 u.1=t then 1 else 0
  | .inr (.inl (.inl u))=>if u.2.val=dp1GammaSeat2039 u.1 then 1 else 0
  | _=>0

theorem dp1GammaEntry2039 (g:DP1Group2039) (t:DP1Tail2039) :
    MvPolynomial.eval dp1RankGammaPoint2039 (dp1PolyGamma2039 g t)=
      if dp1GammaIndex2039 g=t then 1 else 0:=by
  classical
  have h:¬(dp1TailLift2039 t).val<6:=by
    change ¬6+t.val<6
    omega
  have eq:(⟨(dp1TailLift2039 t).val-6,by have ht:=t.isLt;change 6+t.val-6<19;omega⟩:DP1Tail2039)=t:=by
    apply Fin.ext
    change 6+t.val-6=t.val
    omega
  simp only [dp1PolyGamma2039,map_sum,map_add,map_mul,dp1PolyY2039,Fin.val_zero,dif_pos rfl,
    dp1AlphaVar2039,MvPolynomial.eval_X,dp1RankGammaPoint2039,mul_zero,add_zero,dp1PolyX2039,
    dif_neg h,eq,dp1TailVar2039]
  let s:DP1Unused2039 g:=⟨dp1GammaSeat2039 g,dp1GammaSeatValid2039 g⟩
  rw [Finset.sum_eq_single s]
  · change ((if dp1GammaSeat2039 g=dp1GammaSeat2039 g ∧ dp1GammaIndex2039 g=t then 1 else 0):ℂ)*
      (if dp1GammaSeat2039 g=dp1GammaSeat2039 g then 1 else 0)=_
    simp
  · intro s' _ ne
    have bad:s'.val≠dp1GammaSeat2039 g:=fun hh=>ne (Subtype.ext hh)
    simp [bad]
  · simp

theorem dp1PolyGammaWitness2039 :
    ∃ point:DP1Var2039→ℂ,
      Function.Surjective (dp1PolyGamma2039.map (MvPolynomial.eval point)).mulVec:=by
  classical
  refine ⟨dp1RankGammaPoint2039,?_⟩
  intro z
  let x:DP1Tail2039→ℂ:=fun t=>∑ g:DP1Group2039,if dp1GammaIndex2039 g=t then z g else 0
  refine ⟨x,?_⟩
  funext g
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,dp1GammaEntry2039]
  rw [Finset.sum_eq_single (dp1GammaIndex2039 g)]
  · simp only [if_true,one_mul,x]
    rw [Finset.sum_eq_single g]
    · simp
    · intro v _ ne
      have hne:dp1GammaIndex2039 v≠dp1GammaIndex2039 g:=fun eq=>ne (dp1GammaIndexUnique2039 eq)
      simp [hne]
    · simp
  · intro t _ ne
    simp [Ne.symm ne]
  · simp

abbrev DP1RankGate2039 := Unit⊕(Unit⊕DP1B2039)
def dp1RankRows2039 : DP1RankGate2039→Type
  | .inl _=>DP1Nonleader2039
  | .inr (.inl _)=>DP1Group2039
  | .inr (.inr _)=>DP1DualCol2039
def dp1RankCols2039 : DP1RankGate2039→Type
  | .inl _=>DP1Free2039
  | .inr (.inl _)=>DP1Tail2039
  | .inr (.inr _)=>DP1DualRow2039
noncomputable instance (i:DP1RankGate2039) : Fintype (dp1RankRows2039 i):=by
  cases i with
  | inl u=>exact inferInstanceAs (Fintype DP1Nonleader2039)
  | inr i=>cases i with
    | inl u=>exact inferInstanceAs (Fintype DP1Group2039)
    | inr b=>exact inferInstanceAs (Fintype DP1DualCol2039)
noncomputable instance (i:DP1RankGate2039) : Fintype (dp1RankCols2039 i):=by
  cases i with
  | inl u=>exact inferInstanceAs (Fintype DP1Free2039)
  | inr i=>cases i with
    | inl u=>exact inferInstanceAs (Fintype DP1Tail2039)
    | inr b=>exact inferInstanceAs (Fintype DP1DualRow2039)
noncomputable instance (i:DP1RankGate2039) : DecidableEq (dp1RankRows2039 i):=by
  cases i with
  | inl u=>exact inferInstanceAs (DecidableEq DP1Nonleader2039)
  | inr i=>cases i with
    | inl u=>exact inferInstanceAs (DecidableEq DP1Group2039)
    | inr b=>exact inferInstanceAs (DecidableEq DP1DualCol2039)

def dp1RankMatrix2039 (i:DP1RankGate2039) : Matrix (dp1RankRows2039 i) (dp1RankCols2039 i) DP1Poly2039 :=
  match i with
  | .inl _=>dp1PolyAFree2039
  | .inr (.inl _)=>dp1PolyGamma2039
  | .inr (.inr b)=>(dp1PolyL2039 b).transpose

/-- One common actual affine source tuple simultaneously satisfies physical
A0-free surjectivity, real private gamma surjectivity and ALL four actual
q6 conormal injectivities. Auxiliary choices need NOT coexist. No arbitrary
matrix substitutions; invoke the prior accepted polynomial theorem. -/
theorem dp1CommonRank2039 (q:DP1Poly2039) (hq:q≠0) :
    ∃ point:DP1Var2039→ℂ,MvPolynomial.eval point q≠0 ∧
      Function.Surjective (dp1PolyAFree2039.map (MvPolynomial.eval point)).mulVec ∧
      Function.Surjective (dp1PolyGamma2039.map (MvPolynomial.eval point)).mulVec ∧
      ∀ b:DP1B2039,Function.Injective ((dp1PolyL2039 b).map (MvPolynomial.eval point)).mulVec :=by
  classical
  have each:∀ i:DP1RankGate2039,∃ point:DP1Var2039→ℂ,
      Function.Surjective ((dp1RankMatrix2039 i).map (MvPolynomial.eval point)).mulVec:=by
    intro i
    rcases i with u|i
    · cases u
      exact dp1PolyAFreeWitness2039
    · rcases i with u|b
      · cases u
        exact dp1PolyGammaWitness2039
      · exact dp1PolyLTransposeWitness2039 b
  obtain ⟨p,hp,rank⟩:=common_polynomial_surjective dp1RankMatrix2039 each q hq
  refine ⟨p,hp,rank (.inl ()),rank (.inr (.inl ())),?_⟩
  intro b
  have ht:=rank (.inr (.inr b))
  change Function.Surjective (((dp1PolyL2039 b).map (MvPolynomial.eval p)).transpose).mulVec at ht
  exact fbDistinctInjOfTransposeSurj2039 _ ht

#print axioms dp1RankTailBound2039
#print axioms dp1RankIndexUnique2039
#print axioms dp1RankAFreeEntry2039
#print axioms dp1PolyAFreeWitness2039
#print axioms dp1GammaSeatValid2039
#print axioms dp1GammaIndexUnique2039
#print axioms dp1GammaEntry2039
#print axioms dp1PolyGammaWitness2039
#print axioms dp1CommonRank2039
end
end RectangularH3.FBOriginalV24
