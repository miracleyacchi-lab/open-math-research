import Clip61
import Overlap97
namespace RectangularH3.Upper.Link
open Paper89 CrossRange Backwards107
set_option Elab.async false
set_option maxHeartbeats 16400000
set_option maxRecDepth 120000
variable {a b c : ℕ}

def short (P : Scope) : Scope := fun a b c=>P a b c ∧ b≤60
def finalThree (P H : Scope) : Prop :=
  fourthAt (highScope P) H ∧ fourthAt (short (groupScope P)) H ∧ fourthAt (short (parityScope P)) H

theorem step61 (g : part) (ha : 48≤a) (ab : a≤b) (hb : b=61)
    (lo : L a b<c) (bot : 5*L a b≤deficit a b c) (top : deficit a b c≤6*L a b) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,rfl,_,_,_,_,_,_,_,_,_,h⟩:=mid61 ha ab (by omega) (by omega) lo bot top
  exact g h

theorem tighten (g : part) (P H : Scope) (guard : ∀ {a b c : ℕ}, P a b c → commonFive a b c) :
    fourthAt P H ↔ fourthAt (short P) H := by
  constructor
  · exact fun f a b c st p=>f st ⟨p.1.1,p.2⟩
  intro f a b c st p lo gap ha hn hard
  by_cases w : b≤60
  · exact f st ⟨⟨p.1,w⟩,p.2⟩ lo gap ha hn hard
  obtain ⟨_,_,h,_,_,z,x,_⟩:=guard p.1
  exact step61 g ha st.ordered₁ (by omega) (by omega) z.le x.le

theorem smallFinal (g : part) (o : outcome) (P H : Scope) :
    fourthAt P H ↔ finalThree P H :=
  (o.2.1 P H).trans (and_congr Iff.rfl (and_congr
   (tighten g (groupScope P) H (fun p=>p.2.1)) (tighten g (parityScope P) H (fun p=>p.2.1))))

theorem through61 (g : part) (o : outcome) (st : Strict a b c) (ha : 48≤a)
    (lo : L a b<c) (gap : 3*b<deficit a b c) (top : deficit a b c≤6*L a b)
    (hb : 61≤b) : GridSpan a b c (a*b*c ⌈/⌉ (a+b+c-2)) := by
  by_cases h : 62≤b
  · exact o.2.2.1 st ha lo gap (.inr (.inl ⟨h,top⟩))
  by_cases l : deficit a b c≤5*L a b
  · exact o.2.2.1 st ha lo gap (.inl l)
  exact step61 g ha st.ordered₁ (by omega) lo (by omega) top
theorem cap600 (h : commonFive a b c) (bnd : b≤60) :
    c≤600 ∧ expected a b c≤3009 := by
  obtain ⟨ha,ab,_,long,_,big,_,_,_,bal⟩:=h
  let l:=L a b
  let r:=expected a b c
  let e:=deficit a b c
  have ll : l+2=a+b:=by unfold l L;omega
  have lo : 5*l+1≤e:=big
  have hi : r+e=a*b:=by unfold e r;unfold deficit at *;omega
  have low :=Nat.mul_le_mul (show a-5≤55 by omega) (show b-5≤55 by omega)
  have bound : r≤3009:=by
    zify [show 5≤a by omega,show 5≤b by omega] at low hi ll lo ⊢
    nlinarith only [low,hi,ll,lo]
  refine ⟨?_,bound⟩
  by_contra! bad
  have z : c*a*b≤r*(c+l):= (CrossRange.rawVolume (by omega) ab (by omega : L a b≤c)).1
  have u:=Nat.mul_le_mul bad lo
  have v:=Nat.mul_le_mul_right l bound
  have w:=congrArg (fun t=>c*t) hi
  nlinarith only [z,u,v,w,show l≤118 by omega]
#print axioms cap600
#print axioms step61
#print axioms tighten
#print axioms smallFinal
#print axioms through61
end RectangularH3.Upper.Link
