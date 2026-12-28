import Final661
import Stripe664
import Stripe667
namespace RectangularH3.Upper.Ridge
open Link Paper89 Backwards107 CrossRange Move
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

theorem high668 (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (st : Strict a b c) (ha : 48≤a) (lo : L a b<c)
    (big : 6*L a b≤deficit a b c)
    (ok : (79≤b ∧ deficit a b c≤7*L a b) ∨ (120≤b ∧ deficit a b c≤8*L a b) ∨
      (195≤b ∧ deficit a b c≤9*L a b) ∨ (245≤b ∧ deficit a b c≤10*L a b) ∨
      (350≤b ∧ deficit a b c≤11*L a b) ∨ (2*L a b≤c+5 ∧ wide644 a b c)) :
    GridSpan a b c (expected a b c) := by
  by_cases h : 10*L a b≤deficit a b c ∧ 350≤b ∧ deficit a b c≤11*L a b
  · exact build625 u f g T r st (.inr (.inl ⟨12,stripe667 ha st.ordered₁ h.2.1 lo h.1 h.2.2⟩))
  by_cases k : 9*L a b≤deficit a b c ∧ 245≤b ∧ deficit a b c≤10*L a b
  · exact build625 u f g T r st (.inr (.inl ⟨11,stripe664 ha st.ordered₁ k.2.1 lo k.1 k.2.2⟩))
  exact high661 u f g T r st ha lo big (by unfold wide644 at ok ⊢;omega)

theorem tail668 {t w r : ℕ} (ha : 48≤a) (ab : a≤b) (lo : L a b<c)
    (ht : 8≤t) (wt : t≤a) (big : t*L a b<deficit a b c)
    (hb : b≤w) (sh : (w-t)*(w-t)+2*t≤r+t*t+1) :
    t*c≤expected a b c ∧ expected a b c≤r := by
  have ll : L a b+2=a+b:=by unfold L;omega
  have lp : 0<L a b:=by omega
  have eq : expected a b c+deficit a b c=a*b:=by
    have :=Nat.mul_pos (by omega : 0<t) lp
    unfold deficit at *;omega
  have z:=congrArg (fun i=>c*i) eq
  have price : c*deficit a b c≤expected a b c*L a b:=by
    nlinarith only [z,(rawVolume (by omega) ab lo.le).1]
  constructor
  · apply Nat.le_of_mul_le_mul_right (c:=L a b) _ lp
    nlinarith only [price,Nat.mul_le_mul_left c big.le]
  have v:=Nat.mul_le_mul (show a-t≤w-t by omega) (show b-t≤w-t by omega)
  have k:=congrArg (fun x=>t*x) ll
  zify [wt,show t≤b by omega,show t≤w by omega] at k v eq sh big ⊢
  nlinarith only [k,v,eq,sh,big]

def final668 (P : Scope) : Scope := fun a b c=>
  final661 P a b c ∧
    (9*L a b<deficit a b c → deficit a b c≤10*L a b →
      b≤244 ∧ c≤6129 ∧ expected a b c≤55161) ∧
    (10*L a b<deficit a b c → deficit a b c≤11*L a b →
      b≤349 ∧ c≤11484 ∧ expected a b c≤114840)

theorem finish668 (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (pay : Move.pays) (s : usable654) (P H : Scope) :
    fourthAt P H ↔ fourthAt (final668 P) H := by
  refine (finish661 u f g T r pay s P H).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  have z : still P a b c:=p.1.1.1.1
  have nope : ¬found a b c:=z.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine w st ⟨⟨p.1,?_,?_⟩,p.2⟩ lo gap ha nh hard
  · intro x y
    have b9 : b≤244:=by
      by_contra! h
      exact nope (.inr (.inl ⟨11,stripe664 ha st.ordered₁ h (by omega) x.le y⟩))
    have h:=tail668 (r:=55161) ha st.ordered₁ (by omega) (by decide) (by omega) x b9 (by decide)
    exact ⟨b9,by omega,h.2⟩
  intro x y
  have b10 : b≤349:=by
    by_contra! h
    exact nope (.inr (.inl ⟨12,stripe667 ha st.ordered₁ h (by omega) x.le y⟩))
  have h:=tail668 (r:=114840) ha st.ordered₁ (by omega) (by decide) (by omega) x b10 (by decide)
  exact ⟨b10,by omega,h.2⟩
#print axioms high668
#print axioms finish668
end RectangularH3.Upper.Ridge
