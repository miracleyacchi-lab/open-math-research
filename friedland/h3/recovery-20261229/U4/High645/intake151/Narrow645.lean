import Focus644
namespace RectangularH3.Upper.Ridge
open Link Paper89 CrossRange Backwards107
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 165000
variable {a b c : ℕ}

def still (P : Scope) : Scope := fun a b c =>
  remnant P a b c ∧ (2*L a b≤c+5 → ¬wide644 a b c) ∧
    ((deficit a b c≤7*L a b ∧ b≤78 ∧ c≤859 ∧ expected a b c≤5159) ∨
     (7*L a b<deficit a b c ∧ deficit a b c≤8*L a b ∧ b≤119 ∧ c≤1786 ∧ expected a b c≤12508) ∨
     8*L a b<deficit a b c)

theorem narrow (P H : Scope) : fourthAt (remnant P) H ↔ fourthAt (still P) H := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  have big : 6*L a b<deficit a b c:=p.1.1.1.2
  have nope : ¬found a b c:=p.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  obtain ⟨small,med,wide⟩:=cap ha st.ordered₁ (by omega) big nope
  refine w st ⟨⟨p.1,wide,?_⟩,p.2⟩ lo gap ha nh hard
  rcases le_or_gt (deficit a b c) (7*L a b) with l|l
  · exact .inl ⟨l,small l⟩
  rcases le_or_gt (deficit a b c) (8*L a b) with k|k
  · exact .inr (.inl ⟨l,k,med l k⟩)
  exact .inr (.inr k)

theorem finish645 (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (pay : Move.pays) (P H : Scope) :
    fourthAt P H ↔ fourthAt (still P) H :=
  (finish533 u f g T r pay P H).trans (narrow P H)

theorem highGrid (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (st : Strict a b c) (ha : 48≤a) (lo : L a b<c)
    (big : 6*L a b≤deficit a b c)
    (ok : (79≤b ∧ deficit a b c≤7*L a b) ∨ (120≤b ∧ deficit a b c≤8*L a b) ∨
      (2*L a b≤c+5 ∧ wide644 a b c)) : GridSpan a b c (expected a b c) :=
  build625 u f g T r st (early ha st.ordered₁ lo big ok)
#print axioms highGrid
#print axioms finish645
end RectangularH3.Upper.Ridge
