import Late532
import Columns531
import One635

namespace RectangularH3.Upper.Ridge
open Paper89 Link CrossRange Backwards107
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 133000
variable {a b c s l e r : ℕ}

/-- Shift by six so the clipped large-rank test also works on 2L-5,...,2L-1. -/
def index (a b c : ℕ) := (deficit a b c+6)/L a b
def wide (a b c : ℕ) : Prop :=
  8*((index a b c+1)*(index a b c+1))≤b

theorem size (ha : 48≤a) (ab : a≤b) (ll : l+2=a+b)
    (cc : 2*l≤c+5) (low : s*l≤e+6)
    (eq : r+e=a*b) (price : c*e≤r*l) : 3*s<a := by
  have t:=Nat.mul_le_mul_right e cc
  have v:=congrArg (fun i=>i*l) eq
  have z:=(show 3*l*e≤a*b*l+5*e by nlinarith only [t,v,price])
  have q:=Nat.mul_le_mul_left (3*l-5) low
  have x:=(show (3*l-5)*s≤a*b+18 by
    apply Nat.le_of_mul_le_mul_right (c:=l) _ (by omega)
    zify [show 5≤3*l by omega] at q ⊢
    nlinarith only [q,z])
  by_contra! neg
  have u:=Nat.mul_le_mul_left (3*l-5) neg
  have g:=congrArg (fun i=>a*i) ll
  have h:=Nat.mul_le_mul_left a ha
  zify [show 5≤3*l by omega] at x u
  nlinarith only [u,g,x,h,ha]

theorem facts (ha : 48≤a) (ab : a≤b) (cc : 2*L a b≤c+5)
    (big : 6*L a b≤deficit a b c) :
    let l:=L a b
    let e:=deficit a b c
    let s:=index a b c
    6≤s ∧ s*l≤e+6 ∧ e+6<(s+1)*l ∧ 3*s<a ∧
      expected a b c+e=a*b ∧ c*e≤expected a b c*l := by
  intro l e s
  have ll : l+2=a+b:=by unfold l L;omega
  have eq : expected a b c+e=a*b:=by unfold e deficit at *;omega
  have x:=congrArg (fun i=>c*i) eq
  have vol : c*e≤expected a b c*l:=by
    have u:=(rawVolume (by omega) ab (show L a b≤c by omega)).1
    unfold l
    nlinarith only [x,u]
  have lo : s*l≤e+6:=Nat.div_mul_le_self _ _
  refine ⟨(Nat.le_div_iff_mul_le (show 0<l by omega)).2 (by omega),lo,?_,
    size ha ab ll cc lo eq vol,eq,vol⟩
  exact (Nat.div_lt_iff_lt_mul (show 0<l by omega)).mp (Nat.lt_succ_self s)

theorem wideOfSquare (ha : 48≤a) (ab : a≤b) (cc : 2*L a b≤c+5)
    (big : 6*L a b≤deficit a b c) (sq : a*a≤b) : wide a b c := by
  obtain ⟨_,_,_,fit,_⟩:=facts ha ab cc big
  let s:=index a b c
  have t:=Nat.mul_le_mul (show 3*(s+1)≤a+2 by omega) (show 3*(s+1)≤a+2 by omega)
  change 8*((s+1)*(s+1))≤b
  nlinarith only [sq,t,Nat.mul_le_mul_left a ha,ha]

theorem witness (ha : 48≤a) (ab : a≤b) (cc : 2*L a b≤c+5)
    (big : 6*L a b≤deficit a b c) (space : wide a b c) :
    Paper89.ready a b c (index a b c+2) := by
  have ll : L a b+2=a+b:=by unfold L;omega
  obtain ⟨hs,lo,hi,fit,eq,price⟩:=facts ha ab cc big
  exact ⟨by omega,by omega,allocation ha ab ll hs fit space lo (by omega),
    works ha ab ll cc hs fit space big lo hi eq price⟩

theorem outerGrid (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (real : bank89 T) (st : Strict a b c)
    (ha : 48≤a) (cc : 2*L a b≤c+5) (big : 6*L a b≤deficit a b c) (space : wide a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨p,q,x,y⟩:=witness ha st.ordered₁ cc big space
  exact real (j:=index a b c+2) st ⟨p,q,x,.inr y⟩

def remnant (P : Scope) : Scope := fun a b c=>
  last635 P a b c ∧ (2*L a b≤c+5 → ¬wide a b c ∧ b<a*a)

theorem smaller (P H : Scope) :
    fourthAt (last635 P) H ↔ fourthAt (remnant P) H := by
  constructor
  · exact fun g a b c st p=>g st ⟨p.1.1,p.2⟩
  intro g a b c st p lo gap ha nh hard
  have big : 6*L a b<deficit a b c:=p.1.1.2
  have nope : ¬found a b c:=p.1.1.1.1.1.1.1.1.1.1.1.1.2
  have q (cc : 2*L a b≤c+5) : ¬wide a b c ∧ b<a*a := by
    have neg : ¬wide a b c:=fun t=>nope (.inr (.inl ⟨_,witness ha st.ordered₁ cc big.le t⟩))
    exact ⟨neg,lt_of_not_ge (fun h=>neg (wideOfSquare ha st.ordered₁ cc big.le h))⟩
  exact g st ⟨⟨p.1,q⟩,p.2⟩ lo gap ha nh hard

theorem finish533 (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (pay : Move.pays) (P H : Scope) :
    fourthAt P H ↔ fourthAt (remnant P) H :=
  (onlyHigh u f g T r pay P H).trans (smaller P H)

#print axioms witness
#print axioms outerGrid
#print axioms smaller
#print axioms finish533
end RectangularH3.Upper.Ridge
