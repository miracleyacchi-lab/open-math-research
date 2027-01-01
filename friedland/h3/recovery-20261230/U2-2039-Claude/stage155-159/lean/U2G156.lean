import U2Stage142
import U2G155
open RectangularH3.Backwards107
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}
namespace Raw
variable {D:Raw}
noncomputable section

def ib (b:Bool):ℤ:=if b then 1 else 0
@[simp] theorem castib (b:Bool):((ib b:ℤ):F)=bit b:=by cases b <;>simp [ib]

abbrev Other (o:D.OK):=↥((Set.range (pt o))ᶜ)
abbrev Pts (o:D.OK):=Fin D.T ⊕ Other o

def enumerate (o:D.OK) (eq:D.T+(D.a*D.b-D.n)=r):Pts o ≃ Fin r:=by
  classical
  letI:Fintype ↥(Set.range (pt o)):=Fintype.ofFinite _
  letI:Fintype (Other o):=Fintype.ofFinite _
  apply Fintype.equivOfCardEq
  have h:=Fintype.card_congr (Equiv.ofInjective (pt o) (inj154 o))
  rw [Fintype.card_fin] at h
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_compl_set,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,←h,Nat.mul_comm D.b D.a]
  exact eq

def Xv (o:D.OK) (u:Pts o) (i:Fin D.a):ℤ:=match u with
  | .inl t=>ib ((D.X t.val).testBit i.val)
  | .inr v=>ib (decide (i.val=v.val.2.val))
def Yv (o:D.OK) (u:Pts o) (j:Fin D.b):ℤ:=match u with
  | .inl t=>ib ((D.Y t.val).testBit j.val)
  | .inr v=>ib (decide (j.val=v.val.1.val))

def Gv (D:Raw) (g:Fin D.k) (t:Fin D.T):ℤ:=ib (D.gb g.val t.val)

theorem direct156 (o:D.OK) (e:Pts o ≃ Fin r):
    Gale.RawFieldDirect2135 (fun t:Fin D.T=>e (.inl t))
      (fun g t=>(D.Gv g t:F)) (fun u i=>(Xv o (e.symm u) i:F))
      (fun u j=>(Yv o (e.symm u) j:F)):=by
  intro Z rad left right joint
  have rad' (s:Fin D.T) (v:Pts o):
      ∑j:Fin D.b,(Yv o v j:F)*∑i:Fin D.a,(Xv o v i:F)*Z s j i=0:=by
    simpa only [Equiv.symm_apply_apply] using rad s (e v)
  apply back155 o Z
  · intro s v hv
    have z:=rad' s (.inr ⟨v,hv⟩)
    simp only [Xv,Yv,castib] at z
    rw [delta155 v.1,delta155 v.2] at z
    exact z
  · intro s t
    simpa only [Xv,Yv,castib] using rad' s (.inl t)
  · intro s i
    simpa only [Equiv.symm_apply_apply,Yv,castib] using left s i
  · intro s j
    simpa only [Equiv.symm_apply_apply,Xv,castib] using right s j
  intro g j i
  simpa only [Gv,castib] using joint g j i

theorem hit156 (h:D.check=true) (eq:D.T+(D.a*D.b-D.n)=expected D.a D.b c)
    (hc:c≤expected D.a D.b c)
    (size:D.k*expected D.a D.b c≤D.T*(expected D.a D.b c-c)):
    effectiveFloorRawPeriodHit560185 D.a D.b c:=by
  have o:=checked h
  refine ⟨D.k,0,D.T,2,o.hk,Nat.prime_two,hc,by simpa only [Nat.mul_zero,Nat.zero_add] using size,?_⟩
  unfold Gale.M2FloorSupport2135
  rw [show D.k*0+D.T=D.T by simp]
  let e:=enumerate o eq
  refine ⟨Function.Embedding.inl.trans e.toEmbedding, D.Gv,fun u=>Xv o (e.symm u),
    fun u=>Yv o (e.symm u),?_,direct156 o e⟩
  intro g t
  simp only [Nat.mul_zero,Nat.zero_add]
  refine ⟨by omega,fun _ ht=>?_⟩
  simp [Gv,gb,ht,ib]

#print axioms hit156
end
end Raw
end RectangularH3.U2Jan.Binary
