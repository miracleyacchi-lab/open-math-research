import Outer533
import Nine638
import Ten641
import Price643
namespace RectangularH3.Upper.Ridge
open Link Paper89 CrossRange Backwards107
set_option Elab.async false
set_option maxHeartbeats 19000000
set_option maxRecDepth 160000
variable {a b c : ℕ}

def wide644 (a b c : ℕ) := 4*((index a b c+4)*(index a b c+4))≤b

theorem early (ha : 48≤a) (ab : a≤b) (lo : L a b<c) (big : 6*L a b≤deficit a b c)
    (ok : (79≤b ∧ deficit a b c≤7*L a b) ∨ (120≤b ∧ deficit a b c≤8*L a b) ∨
      (2*L a b≤c+5 ∧ wide644 a b c)) : found a b c := by
  by_cases t:79≤b ∧ deficit a b c≤7*L a b
  · rcases nine ha ab t.1 lo big t.2 with w|w
    · exact .inr (.inl ⟨8,w⟩)
    exact .inr (.inr (.inr ⟨8,w⟩))
  rcases ok with h|⟨hb,top⟩|⟨cc,space⟩
  · contradiction
  · rcases ten ha ab hb lo (by omega) top with w|w
    · exact .inr (.inl ⟨9,w⟩)
    exact .inr (.inr (.inr ⟨9,w⟩))
  have ll : L a b+2=a+b:=by unfold L;omega
  obtain ⟨hs,low,hi,fit,eq,price⟩:=facts ha ab cc big
  exact .inr (.inl ⟨index a b c+2,by omega,by omega,alloc642 ha ab ll hs fit space low (by omega),
    works643 ha ab ll cc hs fit space big low hi eq price⟩)

theorem cap (ha : 48≤a) (ab : a≤b) (lo : L a b<c) (big : 6*L a b<deficit a b c)
    (miss : ¬found a b c) :
    (deficit a b c≤7*L a b → b≤78 ∧ c≤859 ∧ expected a b c≤5159) ∧
    (7*L a b<deficit a b c → deficit a b c≤8*L a b → b≤119 ∧ c≤1786 ∧ expected a b c≤12508) ∧
    (2*L a b≤c+5 → ¬wide644 a b c) := by
  have fail:=mt (early ha ab lo big.le) miss
  have ll : L a b+2=a+b:=by unfold L;omega
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have z:=congrArg (fun i=>c*i) eq
  have price : c*deficit a b c≤expected a b c*L a b:=by
    nlinarith only [z,(rawVolume (by omega) ab lo.le).1]
  refine ⟨?_,?_,fun cc w=>fail (.inr (.inr ⟨cc,w⟩))⟩
  · intro h
    have hb:b≤78:=by omega
    have e:=Nat.mul_le_mul (show a-6≤72 by omega) (show b-6≤72 by omega)
    have r : expected a b c≤5159:=by
      zify [show 6≤a by omega,show 6≤b by omega] at e eq ll big ⊢
      nlinarith only [e,eq,ll,big]
    refine ⟨hb,?_,r⟩
    by_contra! q
    nlinarith only [price,Nat.mul_le_mul q big.le,Nat.mul_le_mul_right (L a b) r,show 0<L a b by omega]
  intro x h
  have hb:b≤119:=by omega
  have e:=Nat.mul_le_mul (show a-7≤112 by omega) (show b-7≤112 by omega)
  have r : expected a b c≤12508:=by
    zify [show 7≤a by omega,show 7≤b by omega] at e eq ll x ⊢
    nlinarith only [e,eq,ll,x]
  refine ⟨hb,?_,r⟩
  by_contra! q
  nlinarith only [price,Nat.mul_le_mul q x.le,Nat.mul_le_mul_right (L a b) r,show 0<L a b by omega]
#print axioms cap
end RectangularH3.Upper.Ridge
