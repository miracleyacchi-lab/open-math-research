import FBGlobalSlopeAssemblyV2

/- Actual direction labels for the V.4 ordered-pair geometry. Each tag
   comes only from literal column blocks and real marked coordinates.
   No independent copies of an ordinary or private velocity are introduced. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K A B O E P F S : Type*} [CommRing K]
variable [Fintype A] [Fintype B] [DecidableEq O] [DecidableEq E]

/-- Genuine physical directions: free quotient entries; ordinary B/A
    factor velocities; private B/A arm direction velocities. -/
abbrev PhysDirection (F E O B A P : Type*) :=
  (F×E) ⊕ ((O×B) ⊕ ((O×A) ⊕ ((P×B) ⊕ (P×A))))

def physTag (blockB : B→S) (blockO : O→S) (blockE : E→S)
    (freeCell : F→A×B) (privateCell : P→A×B) (ownerB : P→B) :
    PhysDirection F E O B A P→S×S
  | .inl fe => (blockB (freeCell fe.1).2,blockE fe.2)
  | .inr (.inl ob) => (blockO ob.1,blockB ob.2)
  | .inr (.inr (.inl oa)) => (blockO oa.1,blockO oa.1)
  | .inr (.inr (.inr (.inl pb))) => (blockB (privateCell pb.1).2,blockB pb.2)
  | .inr (.inr (.inr (.inr pa))) => (blockB (privateCell pa.1).2,blockB (ownerB pa.1))

def physSource (X:O→A→K) (Y:O→B→K) (freeCell:F→A×B) (privateCell:P→A×B) :
    PhysDirection F E O B A P→O→K
  | .inl fe, o => X o (freeCell fe.1).1*Y o (freeCell fe.1).2
  | .inr (.inl ob), o => if o=ob.1 then 1 else 0
  | .inr (.inr (.inl oa)), o => if o=oa.1 then 1 else 0
  | .inr (.inr (.inr (.inl pb))), o => X o (privateCell pb.1).1*Y o (privateCell pb.1).2
  | .inr (.inr (.inr (.inr pa))), o => X o (privateCell pa.1).1*Y o (privateCell pa.1).2

def physTarget (X:O→A→K) (Y:O→B→K) (F0:Matrix E (A×B) K) (ownerA:P→A) (ownerB:P→B) :
    PhysDirection F E O B A P→E→K
  | .inl fe,e => if e=fe.2 then 1 else 0
  | .inr (.inl ob),e => ∑ a:A,F0 e (a,ob.2)*X ob.1 a
  | .inr (.inr (.inl oa)),e => ∑ b:B,F0 e (oa.2,b)*Y oa.1 b
  | .inr (.inr (.inr (.inl pb))),e => F0 e (ownerA pb.1,pb.2)
  | .inr (.inr (.inr (.inr pa))),e => F0 e (pa.2,ownerB pa.1)

omit [Fintype A] [Fintype B] [DecidableEq E] in
/-- Source support is exactly the actual ordinary label or true radial
    coordinates of the free/exclusive cell in its source B block. -/
theorem physSource_supported
    (blockB : B→S) (blockO : O→S) (blockE : E→S)
    (X:O→A→K) (Y:O→B→K) (freeCell:F→A×B) (privateCell:P→A×B) (ownerB:P→B)
    (Ysupp:∀o b,blockB b≠blockO o→Y o b=0) :
    ∀ d o,blockO o≠(physTag blockB blockO blockE freeCell privateCell ownerB d).1→
      physSource X Y freeCell privateCell d o=0 := by
  intro d o hn
  rcases d with fe|(ob|(oa|(pb|pa)))
  · simp only [physTag] at hn
    simp only [physSource,Ysupp _ _ (Ne.symm hn),mul_zero]
  · simp only [physTag] at hn
    have h:o≠ob.1:=fun eq=>hn (congrArg blockO eq)
    simp [physSource,h]
  · simp only [physTag] at hn
    have h:o≠oa.1:=fun eq=>hn (congrArg blockO eq)
    simp [physSource,h]
  · simp only [physTag] at hn
    simp only [physSource,Ysupp _ _ (Ne.symm hn),mul_zero]
  · simp only [physTag] at hn
    simp only [physSource,Ysupp _ _ (Ne.symm hn),mul_zero]

omit [DecidableEq O] in
/-- Receiver support uses only the direct-sum quotient and the actual
    ordinary B support: an A velocity stays in its source B block; all
    B velocities and private A/marked-column velocities have their
    actual unique receiving B coordinate/block. -/
theorem physTarget_supported
    (blockB : B→S) (blockO : O→S) (blockE : E→S)
    (X:O→A→K) (Y:O→B→K) (F0:Matrix E (A×B) K)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B)
    (Ysupp:∀o b,blockB b≠blockO o→Y o b=0)
    (Fsupp:∀e a b,blockE e≠blockB b→F0 e (a,b)=0) :
    ∀ d e,blockE e≠(physTag blockB blockO blockE freeCell privateCell ownerB d).2→
      physTarget (F:=F) X Y F0 ownerA ownerB d e=0 := by
  intro d e hn
  rcases d with fe|(ob|(oa|(pb|pa)))
  · simp only [physTag] at hn
    have h:e≠fe.2:=fun eq=>hn (congrArg blockE eq)
    simp [physTarget,h]
  · simp only [physTag] at hn
    simp only [physTarget,Fsupp _ _ _ hn,zero_mul,Finset.sum_const_zero]
  · simp only [physTag] at hn
    simp only [physTarget]
    apply Finset.sum_eq_zero
    intro b _
    by_cases h:blockB b=blockO oa.1
    · have z:blockE e≠blockB b:=by rwa [h]
      rw [Fsupp _ _ _ z,zero_mul]
    · rw [Ysupp _ _ h,mul_zero]
  · simp only [physTag] at hn
    exact Fsupp _ _ _ hn
  · simp only [physTag] at hn
    exact Fsupp _ _ _ hn

/-- These five actual physical direction families satisfy exactly the
    disjoint support needed by combine_physical_pair_solutions. -/
theorem physical_corrections_supported
    (blockB : B→S) (blockO : O→S) (blockE : E→S)
    (X:O→A→K) (Y:O→B→K) (F0:Matrix E (A×B) K)
    (freeCell:F→A×B) (privateCell:P→A×B) (ownerA:P→A) (ownerB:P→B)
    (Ysupp:∀o b,blockB b≠blockO o→Y o b=0)
    (Fsupp:∀e a b,blockE e≠blockB b→F0 e (a,b)=0) :
    ∀ d o e,(blockO o,blockE e)≠physTag blockB blockO blockE freeCell privateCell ownerB d→
      physSource X Y freeCell privateCell d o * physTarget (F:=F) X Y F0 ownerA ownerB d e=0 :=
  physical_outer_supported blockO blockE (physTag blockB blockO blockE freeCell privateCell ownerB)
    (physSource X Y freeCell privateCell) (physTarget X Y F0 ownerA ownerB)
    (physSource_supported blockB blockO blockE X Y freeCell privateCell ownerB Ysupp)
    (physTarget_supported blockB blockO blockE X Y F0 freeCell privateCell ownerA ownerB Ysupp Fsupp)

#print axioms physSource_supported
#print axioms physTarget_supported
#print axioms physical_corrections_supported
end RectangularH3.FBOriginalV24
