import Rows656
import Seam647
namespace RectangularH3.Upper.Ridge
open Link Paper89 Backwards107 CrossRange Move Shared97
set_option Elab.async false
set_option maxHeartbeats 12800000
set_option maxRecDepth 125000

def after657 (P : Scope) : Scope := fun a b c=>
  P a b c ∧ ¬paid655 a b c

theorem swap657 (s : usable654) (P H : Scope) : fourthAt P H ↔ fourthAt (after657 P) H := by
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_cases t : paid655 a b c
  · exact swapGrid s ha st.ordered₁ (by omega) t
  exact w st ⟨⟨p.1,t⟩,p.2⟩ lo gap ha nh hard

def final657 (P : Scope) : Scope := fun a b c=>
  after657 (still P) a b c ∧
    (split647 a b c 6 hyp6 ∨ split647 a b c 7 hyp7 ∨ 8*L a b<deficit a b c)

theorem finish657 (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (pay : Move.pays) (s : usable654) (P H : Scope) :
    fourthAt P H ↔ fourthAt (final657 P) H := by
  refine (finish645 u f g T r pay P H).trans ((swap657 s _ H).trans ?_)
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  exact w st ⟨⟨p.1,seam647 p.1.1 ha st.ordered₁ (by omega)⟩,p.2⟩ lo gap ha nh hard

theorem excluded657 (P : Scope) (x : Record655) (h : x∈book656) :
    ¬final657 P x.a x.b x.c := by
  have w := checked656 x h
  unfold Record655.valid at w
  dsimp only at w
  obtain ⟨ok,t⟩:=Bool.and_eq_true_iff.mp w
  obtain ⟨_,_,_,_,_,_,v⟩:=of_decide_eq_true ok
  exact fun z=>z.1.2 ⟨x.j,v,cycle655 t⟩
#print axioms finish657
#print axioms excluded657
end RectangularH3.Upper.Ridge
