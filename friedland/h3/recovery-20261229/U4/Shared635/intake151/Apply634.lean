import Book631
import Test633
namespace RectangularH3.Upper.Move
open Paper89
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 90000

abbrev Whole := ℕ → ℕ → (r : ℕ) → Type → (K : Type) → Type → Type → (K ↪ Fin r) → Prop
def offer (T : Whole) := ∀ {a b r j : ℕ}, 0<j → j+1<a → a≤b → r≤a*b →
  ∀ q:Fin b → ℕ, (∑ i,q i)=a*b-r+(j+1) → (∀ i,0<q i) → Plan a b j q →
    ∀ (mark : Fin (j+1) ↪ Fin r) (O : Type), T a b r O (Fin (j+1)) (Fin (a-(j+1))) (Fin (b-(j+1))) mark

def turn (T : Whole) := ∀ {a b c r k : ℕ}, a≤b → a≤r → b≤r → r≤a*b → c≤r →
  c*(a*b-r)≤r*L a b → cycleTest49 a b c r k → ∀ mark : Fin k ↪ Fin r,
    T a b r (Fin (r-c)) (Fin k) (Fin (a-k)) (Fin (b-k)) mark → GridSpan a b c r

def pays := ∀ {a b c r j : ℕ}, a≤b → b≤r → r≤a*b → c≤r → c*(a*b-r)≤r*L a b →
  fuel a b (a*b-r) j → cycleTest49 a b c r (j+1) → GridSpan a b c r

theorem join (T : Whole) (provider : offer T) (result : turn T) : pays := by
  intro a b c r j ab br rr cr price h t
  obtain ⟨q,qt,po,fit⟩:=spend h
  have ka:j+1<a:=h.2.1
  have h2:2≤j:=h.1
  let mark:=Fin.castLEEmb (ka.le.trans (ab.trans br))
  exact result ab (ab.trans br) br rr cr price t mark
    (provider (by omega) ka ab rr q qt po fit mark _)

theorem upperFive (pay : pays) {a b c : ℕ} (ha : 48≤a) (ab : a≤b) (hb : b≤60)
    (lo : L a b<c) (bot : 51*L a b<10*deficit a b c) (hi : deficit a b c+30<6*L a b) :
    GridSpan a b c (expected a b c) := by
  have ll : L a b+2=a+b:=by unfold L;omega
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have top : 4*deficit a b c≤23*L a b:=by omega
  obtain ⟨money,_,price⟩:=rich633 ha (by omega) ab lo (by omega) top
  have cr : c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right (c:=L a b) _ (by omega)
    exact (Nat.mul_le_mul_left c (by omega)).trans price
  have ct:=test633 ha ab (by omega) lo (by omega) top
  exact pay (j:=7) ab (by omega) (by omega) cr price (entry ha ab hb bot hi) ⟨ct.1,by omega,ct.2.2⟩
#print axioms join
#print axioms upperFive
end RectangularH3.Upper.Move
