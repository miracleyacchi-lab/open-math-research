import FBV4LocalOriginalTemplateV4_2039
import FBV4LocalSelectedIntoFull
import FBCertPair00V2Packed

/- Exact original selected correction and product rows; the fixed
   certificate proof (not run by this generator) is the only rank input. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
namespace V4Pair00LocalBridge
open FBCertPair00V2

def factors:V4LocalFactors 0 where
  X:=fun l a=>X l a
  Y:=fun l b=>Y l b
  RX:=fun l a=>RX l a
  RY:=fun l b=>RY l b
  sameX:=by
    intro l l' e hs
    have eq:l=l' :=Fin.ext e
    subst l'
    rw [same_coordinatesX]
  sameY:=by
    intro l l' b b' e e' hs
    have eq:l=l' :=Fin.ext e
    have eb:b=b' :=Fin.ext e'
    subst l'
    subst b'
    rw [same_coordinatesY]

-- All ownership assertions below come from the original selected
-- physical row induction, not a new test of the row data.
theorem privGate (q:Fin 392) (h:2≤(kind q).val):
    ((ci q).val<6 ∧ 1≤(cj q).val ∧ own q=ci q) ∨
      (6≤(ci q).val ∧ (cj q).val=0 ∧ (own q).val=0) :=by
  rcases actual_ownership q with h0|(h1|⟨hc,hd⟩)
  · omega
  · omega
  · rcases hc with hc|hc
    · exact Or.inl hc
    · exact Or.inr hc.2
theorem dirGate (q:Fin 392) (h:2≤(kind q).val):
    ((kind q).val=2 ∧ ra q=own q) ∨
      ((kind q).val=3 ∧ (own q).val=0 ∧ (rb q).val=0) :=by
  rcases actual_ownership q with h0|(h1|⟨hc,hd⟩)
  · omega
  · omega
  · rcases hd with hd|hd
    · exact Or.inl hd
    · exact Or.inr ⟨hd.1,hd.2.2.1,hd.2.2.2.2⟩

def priv (q:Fin 392) (h:2≤(kind q).val):LPrivate 0:=
  if hc:(ci q).val<6 then .inl (⟨(ci q).val,hc⟩,⟨(cj q).val-1,by change (cj q).val-1<3;omega⟩)
  else .inr (⟨(ci q).val-6,by change (ci q).val-6<19;omega⟩,0)

theorem priv_read (q:Fin 392) (h:2≤(kind q).val):
    v4localPrivateA 0 (priv q h)=ci q ∧
    v4localPrivateB 0 (priv q h)=cj q ∧
    v4localPrivateOwner 0 (priv q h)=own q :=by
  rcases privGate q h with a|a
  · have hc:(ci q).val<6:=a.1
    refine ⟨?_,?_,?_⟩ <;> apply Fin.ext <;>
      simp [priv,hc,v4localPrivateA,v4localPrivateB,v4localPrivateOwner,v4ls,v4pairSpec,a.2.2] <;> omega
  · have hc:¬ (ci q).val<6:=by omega
    refine ⟨?_,?_,?_⟩ <;> apply Fin.ext <;>
      simp [priv,hc,v4localPrivateA,v4localPrivateB,v4localPrivateOwner,v4ls,v4pairSpec,a.2] <;> omega

def labels (q:Fin 392):LCorr 0:=
  if h0:(kind q).val=0 then .inl (lab q,rb q)
  else if h1:(kind q).val=1 then .inr (.inl ⟨(lab q,ra q),by
    rfl⟩)
  else
    let hk:2≤(kind q).val:=by omega
    if h2:(kind q).val=2 then .inr (.inr (.inl (priv q hk,rb q)))
    else .inr (.inr (.inr ⟨(priv q hk,ra q),by
      have d:=dirGate q hk
      have ownEq:(own q).val=0:=by rcases d with d|d <;> omega
      refine ⟨rfl,?_⟩
      rw [(priv_read q hk).2.2]
      exact ownEq⟩))

theorem a_read:Aint.map (Int.castRingHom ℂ)=v4localA 0 factors:=by
  ext l t
  change (((ANat l t:Nat):Int):ℂ)=_
  simp [ANat,v4localA,factors,freeI,freeJ,v4localFreeA,v4localFreeB,v4la,v4ls,v4pairSpec]

theorem b_read:Bint.map (Int.castRingHom ℂ)=v4localB 0 factors:=by
  ext l t
  by_cases hl:l.val<71
  · simp [Bint,BNat,v4localB,v4localNr,v4la,v4lt,v4pairSpec,factors,v4localRecvA,v4localRecvB,recvA,recvB,hl]
  · simp [Bint,BNat,v4localB,v4localNr,v4la,v4lt,v4pairSpec,v4lCp,v4lsame,hl]

theorem corr_read (q:Fin 392):(Cint q).map (Int.castRingHom ℂ)=v4localCorr 0 factors (labels q):=by
  ext l t
  have ta:v4localRecvA 0 t=recvA t:=rfl
  have tb:v4localRecvB 0 t=recvB t:=rfl
  by_cases h0:(kind q).val=0
  · have hlt:(kind q).val<2:=by omega
    by_cases e:l=lab q <;> by_cases eb:recvB t=rb q <;>
      simp [Cint,outer,VNat,WNat,v4localCorr,factors,labels,h0,hlt,ta,tb,e,eb]
  · by_cases h1:(kind q).val=1
    · have hlt:(kind q).val<2:=by omega
      have mod : (⟨(recvB t).val%4,by omega⟩:Fin 4)=recvB t:=Fin.ext (Nat.mod_eq_of_lt (recvB t).isLt)
      by_cases e:l=lab q <;> by_cases ea:recvA t=ra q <;>
        simp [Cint,outer,VNat,WNat,v4localCorr,factors,labels,h0,h1,hlt,ta,tb,e,ea,mod]
    · have hk:2≤(kind q).val:=by omega
      have hlt:¬(kind q).val<2:=by omega
      have pr:=priv_read q hk
      rcases dirGate q hk with d|d
      · have h2:(kind q).val=2:=d.1
        simp [Cint,outer,VNat,WNat,v4localCorr,factors,labels,h0,h1,h2,hlt,ta,tb,pr.1,pr.2.1,pr.2.2,d.2]
      · have h2:¬(kind q).val=2:=by omega
        have br:rb q=0:=Fin.ext d.2.2
        simp [Cint,outer,VNat,WNat,v4localCorr,factors,labels,h0,h1,h2,hlt,ta,tb,pr.1,pr.2.1,br,Fin.ext_iff]

theorem actual_pair00_local:V4LocalWitness 0:=by
  refine ⟨factors,?_⟩
  exact v4_selected_into_full_ambient _ _ _
    (Aint.map (Int.castRingHom ℂ)) (Bint.map (Int.castRingHom ℂ))
    (fun q=>(Cint q).map (Int.castRingHom ℂ)) labels a_read b_read corr_read ComplexAugmented

#print axioms actual_pair00_local
end V4Pair00LocalBridge
end
end RectangularH3.FBOriginalV24
