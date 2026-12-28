import Advance657
import Eleven660
namespace RectangularH3.Upper.Ridge
open Link Paper89 Backwards107 CrossRange Move
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

theorem high661 (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (st : Strict a b c) (ha : 48≤a) (lo : L a b<c)
    (big : 6*L a b≤deficit a b c)
    (ok : (79≤b ∧ deficit a b c≤7*L a b) ∨ (120≤b ∧ deficit a b c≤8*L a b) ∨
      (195≤b ∧ deficit a b c≤9*L a b) ∨ (2*L a b≤c+5 ∧ wide644 a b c)) :
    GridSpan a b c (expected a b c) := by
  by_cases h : 8*L a b≤deficit a b c ∧ 195≤b ∧ deficit a b c≤9*L a b
  · exact build625 u f g T r st (.inr (.inl ⟨10,eleven660 ha st.ordered₁ h.2.1 lo h.1 h.2.2⟩))
  exact highGrid u f g T r st ha lo big (by unfold wide644 at ok ⊢;omega)

theorem bounds661 (ha : 48≤a) (ab : a≤b) (lo : L a b<c)
    (big : 8*L a b<deficit a b c) (top : deficit a b c≤9*L a b) (miss : ¬found a b c) :
    b≤194 ∧ c≤4318 ∧ expected a b c≤34547 := by
  have hb : b≤194:=by
    by_contra! h
    exact miss (.inr (.inl ⟨10,eleven660 ha ab h lo big.le top⟩))
  have ll : L a b+2=a+b:=by unfold L;omega
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have z:=congrArg (fun i=>c*i) eq
  have price : c*deficit a b c≤expected a b c*L a b:=by
    nlinarith only [z,(rawVolume (by omega) ab lo.le).1]
  have e:=Nat.mul_le_mul (show a-8≤186 by omega) (show b-8≤186 by omega)
  have r : expected a b c≤34547:=by
    zify [show 8≤a by omega,show 8≤b by omega] at e eq ll big ⊢
    nlinarith only [e,eq,ll,big]
  refine ⟨hb,?_,r⟩
  by_contra! q
  nlinarith only [price,Nat.mul_le_mul q big.le,Nat.mul_le_mul_right (L a b) r,show 0<L a b by omega]

def final661 (P : Scope) : Scope := fun a b c=>
  final657 P a b c ∧ (8*L a b<deficit a b c → deficit a b c≤9*L a b →
    b≤194 ∧ c≤4318 ∧ expected a b c≤34547)

theorem finish661 (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (pay : Move.pays) (s : usable654) (P H : Scope) :
    fourthAt P H ↔ fourthAt (final661 P) H := by
  refine (finish657 u f g T r pay s P H).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  have z : still P a b c:=p.1.1.1
  have nope : ¬found a b c:=z.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  exact w st ⟨⟨p.1,fun x y=>bounds661 ha st.ordered₁ (by omega) x y nope⟩,p.2⟩ lo gap ha nh hard
#print axioms high661
#print axioms finish661
end RectangularH3.Upper.Ridge
