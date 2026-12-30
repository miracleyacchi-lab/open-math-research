import FBV4LocalOriginalTemplateV4_2039
import FBV4LocalSelectedIntoFull
import FBPair02Lift

/- Exact reuse of the ACCEPTED original pair02 complex augmentation.
   No matrix rank/inverse recomputation. The selected 70 real corrections
   are inserted into the full local physical family at their actual labels.
   Original source fixed mark A0, receiver unmarked singleton. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
namespace V4Pair02LocalBridge
open FBPhysicalPair02

def factors : V4LocalFactors 2 where
  X:=fun l a=>FBPhysicalPair02.X l a
  Y:=fun l b=>FBPhysicalPair02.Y l b
  RX:=fun l a=>FBPhysicalPair02.RX l a
  RY:=fun l b=>FBPhysicalPair02.RY l b
  sameX:=by intro l l' h hs;cases hs
  sameY:=by intro l l' b b' h h' hs;cases hs

def priv (t:Fin 37):LPrivate 2:=
  if h:t.val<18 then .inl (⟨t.val/3,by omega⟩,⟨t.val%3,by omega⟩)
  else .inr (⟨t.val-18,by omega⟩,0)

theorem priv_read (t:Fin 37):
    v4localPrivateA 2 (priv t)=cellI t ∧
    v4localPrivateB 2 (priv t)=cellJ t ∧
    v4localPrivateOwner 2 (priv t)=owner t:=by
  by_cases h:t.val<18
  · refine ⟨?_,?_,?_⟩ <;> apply Fin.ext <;> simp [priv,h,v4localPrivateA,v4localPrivateB,v4localPrivateOwner,cellI,cellJ,owner,v4ls,v4pairSpec]
  · refine ⟨?_,?_,?_⟩ <;> apply Fin.ext <;> simp [priv,h,v4localPrivateA,v4localPrivateB,v4localPrivateOwner,cellI,cellJ,owner,v4ls,v4pairSpec] <;> omega

def labels (i:Fin 70):LCorr 2:=
  if h:rowIndex i<71 then .inl (⟨rowIndex i,h⟩,0)
  else .inr (.inr (.inl (priv (extraIndex i),0)))

theorem a_read : FBPair02Lift.Aint.map (Int.castRingHom ℂ)=v4localA 2 factors:=by
  ext l j
  change (((FBPhysicalPair02.X l (freeI j):Int)*FBPhysicalPair02.Y l (freeJ j):Int):ℂ) = _
  simp [v4localA,factors,v4localFreeA,v4localFreeB,v4la,v4ls,v4pairSpec,freeI,freeJ]

theorem b_read : FBPair02Lift.Bint.map (Int.castRingHom ℂ)=v4localB 2 factors:=by
  ext l j
  have h:l.val<20:=l.isLt
  simp [FBPair02Lift.Bint,v4localB,v4localNr,v4la,v4lt,v4pairSpec,factors,v4localRecvA,v4localRecvB,h]

theorem corr_read (i:Fin 70):(FBPair02Lift.Cint i).map (Int.castRingHom ℂ)=v4localCorr 2 factors (labels i):=by
  ext l j
  have ra:v4localRecvA 2 j=j:=by apply Fin.ext;simp [v4localRecvA,v4lt,v4pairSpec]
  have rb:v4localRecvB 2 j=0:=Subsingleton.elim _ _
  by_cases h:rowIndex i<71
  · by_cases e:l=(⟨rowIndex i,h⟩:Fin 71) <;>
      simp [FBPair02Lift.Cint,labels,h,e,v4localCorr,factors,ra,rb]
  · have z:=priv_read (extraIndex i)
    by_cases e:j=owner (extraIndex i) <;>
      simp [FBPair02Lift.Cint,labels,h,e,v4localCorr,factors,ra,rb,z.1,z.2.1,z.2.2]

/-- Exact original pair02 witness on the full actual local family. -/
theorem actual_pair02_local : V4LocalWitness 2 := by
  refine ⟨factors,?_⟩
  exact v4_selected_into_full_ambient _ _ _
    (FBPair02Lift.Aint.map (Int.castRingHom ℂ)) (FBPair02Lift.Bint.map (Int.castRingHom ℂ))
    (fun i=>(FBPair02Lift.Cint i).map (Int.castRingHom ℂ)) labels a_read b_read corr_read FBPair02Lift.pair02Complex

#print axioms actual_pair02_local
end V4Pair02LocalBridge
end
end RectangularH3.FBOriginalV24
