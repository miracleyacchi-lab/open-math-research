import FBV4LocalOriginalTemplateV5_2039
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
open FBPhysicalPair02 FBPair02KernelV2

def factors : V4LocalFactors 2 where
  X:=fun l a=>FBPhysicalPair02.X l a
  Y:=fun l b=>FBPhysicalPair02.Y l b
  RX:=fun l a=>FBPhysicalPair02.RX l a
  RY:=fun l b=>FBPhysicalPair02.RY l b
  sameX:=by intro l l' h hs;cases hs
  sameY:=by intro l l' b b' h h' hs;cases hs

def b0 : LBdst 2:=⟨0,by decide +kernel⟩
def priv (t:Fin 37):LPrivate 2:=
  if h:t.val<18 then .inl (⟨t.val/3,by omega⟩,⟨t.val%3,by change t.val%3<3;omega⟩)
  else .inr (⟨t.val-18,by change t.val-18<19;omega⟩,⟨0,by decide +kernel⟩)

theorem priv_read (t:Fin 37):
    v4localPrivateA 2 (priv t)=cellI t ∧
    v4localPrivateB 2 (priv t)=cellJ t ∧
    v4localPrivateOwner 2 (priv t)=owner t:=by
  by_cases h:t.val<18
  · refine ⟨?_,?_,?_⟩
    · apply Fin.ext
      simp [priv,h,v4localPrivateA,cellI]
    · apply Fin.ext
      simp [priv,h,v4localPrivateB,cellJ,v4ls,v4pairSpec,Nat.add_comm]
    · apply Fin.ext
      simp [priv,h,v4localPrivateOwner,owner]
  · refine ⟨?_,?_,?_⟩
    · apply Fin.ext
      simp [priv,h,v4localPrivateA,cellI,Nat.add_comm]
    · apply Fin.ext
      simp [priv,h,v4localPrivateB,cellJ]
    · apply Fin.ext
      simp [priv,h,v4localPrivateOwner,owner]

def labels (i:Fin 70):LCorr 2:=
  if h:rowIndex i<71 then .inl (⟨rowIndex i,h⟩,b0)
  else .inr (.inr (.inl (priv (extraIndex i),b0)))

theorem freeA_read (j:LU 2):v4localFreeA 2 j=freeI j:=rfl
theorem freeB_read (j:LU 2):v4localFreeB 2 j=freeJ j:=rfl
theorem recvA_read (j:LD 2):v4localRecvA 2 j=j:=by
  apply Fin.ext
  change j.val/1=j.val
  rw [Nat.div_one]
theorem recvB_read (j:LD 2):v4localRecvB 2 j=b0:=by
  apply Fin.ext
  change j.val%1=0
  omega

theorem a_read : FBPair02Lift.Aint.map (Int.castRingHom ℂ)=v4localA 2 factors:=by
  ext l j
  simp [FBPair02Lift.Aint,v4localA,factors,freeA_read,freeB_read]

theorem b_read : FBPair02Lift.Bint.map (Int.castRingHom ℂ)=v4localB 2 factors:=by
  ext l j
  have h:l.val<v4lNr 2:=l.isLt
  rw [Matrix.map_apply]
  simp [FBPair02Lift.Bint,v4localB,h,factors,recvA_read,recvB_read,b0]

theorem corr_read (i:Fin 70):(FBPair02Lift.Cint i).map (Int.castRingHom ℂ)=v4localCorr 2 factors (labels i):=by
  ext l j
  rw [Matrix.map_apply]
  by_cases h:rowIndex i<71
  · by_cases e:l=(⟨rowIndex i,h⟩:Fin 71)
    · simp [FBPair02Lift.Cint,labels,h,e,v4localCorr,factors,recvA_read,recvB_read]
    · simp [FBPair02Lift.Cint,labels,h,e,v4localCorr]
  · have z:=priv_read (extraIndex i)
    by_cases e:j=owner (extraIndex i)
    · simp [FBPair02Lift.Cint,labels,h,e,v4localCorr,factors,recvA_read,recvB_read,z.1,z.2.1,z.2.2]
    · simp [FBPair02Lift.Cint,labels,h,e,v4localCorr,recvA_read,z.2.2]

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
