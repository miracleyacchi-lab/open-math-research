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
  change (FBPair02Lift.Aint l j:ℂ)=v4localA 2 factors l j
  change (FBPair02Lift.Aint l j:ℂ)=factors.X l (v4localFreeA 2 (j:LU 2))*factors.Y l (v4localFreeB 2 (j:LU 2))
  rw [freeA_read (j:LU 2),freeB_read (j:LU 2)]
  simp [FBPair02Lift.Aint,factors]

theorem b_read : FBPair02Lift.Bint.map (Int.castRingHom ℂ)=v4localB 2 factors:=by
  ext l j
  have h:l.val<v4lNr 2:=l.isLt
  change (FBPair02Lift.Bint l j:ℂ)=v4localB 2 factors l j
  change (FBPair02Lift.Bint l j:ℂ)=(if h:l.val<v4lNr 2 then factors.RX ⟨l.val,h⟩ (v4localRecvA 2 (j:LD 2))*factors.RY ⟨l.val,h⟩ (v4localRecvB 2 (j:LD 2)) else if j.val=v4lCp 2*(v4lt 2).width then 1 else 0)
  rw [dif_pos h,recvA_read (j:LD 2),recvB_read (j:LD 2)]
  have hl:(⟨l.val,h⟩:LOdst 2)=l:=Fin.ext rfl
  rw [hl]
  have hz:(0:Fin 1)=b0:=Fin.ext rfl
  simp only [FBPair02Lift.Bint,Int.cast_mul,Int.cast_natCast]
  change (RX l j:ℂ)*(RY l 0:ℂ)=(RX l j:ℂ)*(RY l b0:ℂ)
  exact congrArg (fun z:Fin 1=>(RX l j:ℂ)*(RY l z:ℂ)) hz

set_option maxRecDepth 4000 in
theorem corr_read (i:Fin 70):(FBPair02Lift.Cint i).map (Int.castRingHom ℂ)=v4localCorr 2 factors (labels i):=by
  classical
  ext l j
  change (FBPair02Lift.Cint i l j:ℂ)=v4localCorr 2 factors (labels i) l j
  by_cases h:rowIndex i<71
  · have labRead:labels i=.inl (⟨rowIndex i,h⟩,b0):=by simp [labels,h]
    have hc:FBPair02Lift.Cint i=(fun l u=>if l=(⟨rowIndex i,h⟩:Fin 71) then (X l u:ℤ) else 0 : Matrix (Fin 71) (Fin 25) ℤ):=by
      unfold FBPair02Lift.Cint
      exact dif_pos h
    have hc0:=congrArg (fun M:Matrix (Fin 71) (Fin 25) ℤ => (M l j:ℂ)) hc
    rw [hc0,labRead]
    have hr : v4localCorr 2 factors (.inl (⟨rowIndex i,h⟩,b0)) (l:LOsrc 2) (j:LD 2) =
      if l=(⟨rowIndex i,h⟩:Fin 71) then
        factors.X ⟨rowIndex i,h⟩ (v4localRecvA 2 (j:LD 2))*
          (if v4localRecvB 2 (j:LD 2)=b0 then 1 else 0)
      else 0 := by rfl
    rw [hr]
    rw [recvA_read (j:LD 2),recvB_read (j:LD 2)]
    by_cases e:l=(⟨rowIndex i,h⟩:Fin 71)
    · simp [e,factors] <;> rfl
    · simp [e]
  · have labRead:labels i=.inr (.inr (.inl (priv (extraIndex i),b0))):=by simp [labels,h]
    have hc:FBPair02Lift.Cint i=(fun l u=>if u=owner (extraIndex i) then (X l (cellI (extraIndex i)):ℤ)*Y l (cellJ (extraIndex i)) else 0 : Matrix (Fin 71) (Fin 25) ℤ):=by
      unfold FBPair02Lift.Cint
      exact dif_neg h
    have hc0:=congrArg (fun M:Matrix (Fin 71) (Fin 25) ℤ => (M l j:ℂ)) hc
    rw [hc0,labRead]
    have hr : v4localCorr 2 factors (.inr (.inr (.inl (priv (extraIndex i),b0)))) (l:LOsrc 2) (j:LD 2) =
      factors.X l (v4localPrivateA 2 (priv (extraIndex i)))*
      factors.Y l (v4localPrivateB 2 (priv (extraIndex i)))*
      (if v4localRecvA 2 (j:LD 2)=v4localPrivateOwner 2 (priv (extraIndex i)) ∧
          v4localRecvB 2 (j:LD 2)=b0 then 1 else 0) := by rfl
    rw [hr]
    have z:=priv_read (extraIndex i)
    rw [recvA_read (j:LD 2),recvB_read (j:LD 2),z.1,z.2.1,z.2.2]
    by_cases e:j=owner (extraIndex i)
    · simp only [if_pos e,Int.cast_mul,Int.cast_natCast]
      split
      next hp => rw [mul_one]; rfl
      next hn => exact False.elim (hn ⟨e,by trivial⟩)
    · simp only [if_neg e,Int.cast_zero]
      split
      next hp => exact False.elim (e hp.1)
      next hn => rw [mul_zero]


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
