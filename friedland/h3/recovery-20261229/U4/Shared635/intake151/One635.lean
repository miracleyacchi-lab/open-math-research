import Both625
import Apply634
namespace RectangularH3.Upper.Link
open Paper89 Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 17000000
set_option maxRecDepth 140000

theorem sharedAll (g : part) (pay : Move.pays) (P H : Scope) : fourthAt (groupScope P) H := by
  apply (tighten g _ H (fun h=>h.2.1)).mpr
  intro a b c st p lo _ ha _ _
  have hb:=p.1.2
  have ab:=st.ordered₁
  have sh:=p.1.1.2.2.1.1
  obtain ⟨_,_,_,_,_,low,_,_,_,eq⟩:=p.1.1.2.1
  rcases le_or_gt (10*deficit a b c) (51*L a b) with l|l
  · exact grid625 g ha ab (by omega) (.inl ⟨hb,low.le,l⟩)
  exact Move.upperFive pay ha ab hb (by omega) l (by omega)

def extra635 (a b c : ℕ) :=
  ∃ j, Move.fuel a b (deficit a b c) j ∧ cycleTest49 a b c (expected a b c) (j+1)
def last635 (P : Scope) : Scope := fun a b c=>highScope (rejectedAll P) a b c ∧ ¬extra635 a b c

theorem extraGrid (pay : Move.pays) {a b c : ℕ} (ha : 48≤a) (ab : a≤b) (lo : L a b<c)
    (h : extra635 a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨j,v,t⟩:=h
  have ll : L a b+2=a+b:=by unfold L;omega
  have el : L a b≤deficit a b c:=t.2.2.2.2.2.1
  have eq : expected a b c+deficit a b c=a*b:=by unfold deficit at *;omega
  have z:=congrArg (fun n=>c*n) eq
  have price : c*deficit a b c≤expected a b c*L a b:=by
    nlinarith only [z,(rawVolume (by omega) ab lo.le).1]
  have cr : c≤expected a b c:=by
    apply Nat.le_of_mul_le_mul_right (c:=L a b) _ (by omega)
    exact (Nat.mul_le_mul_left c el).trans price
  exact pay ab (by omega) (by omega) cr price v t

theorem onlyHigh (u : bank) (f : plan) (g : part) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (r : bank89 T) (pay : Move.pays) (P H : Scope) :
    fourthAt P H ↔ fourthAt (last635 P) H := by
  refine (reduce625 u f g T r P H).trans ?_
  constructor
  · exact fun w a b c st p =>w.1 st ⟨p.1.1,p.2⟩
  intro w
  constructor
  · intro a b c st p lo gap ha nh hard
    by_cases ok : extra635 a b c
    · exact extraGrid pay ha st.ordered₁ (by omega) ok
    exact w st ⟨⟨p.1,ok⟩,p.2⟩ lo gap ha nh hard
  intro a b c st p
  exact sharedAll g pay (rejectedAll P) H st ⟨p.1.1.1,p.2⟩

theorem throughSixAll (g : part) (o : outcome) (pay : Move.pays) (P H : Scope) :
    fourthAt (fun a b c=>P a b c ∧ deficit a b c≤6*L a b) H := by
  apply (o.2.1 _ H).mpr
  refine ⟨?_,sharedAll g pay _ _,parityAll g _ _⟩
  intro a b c st p
  have h:=p.1.2
  have q : deficit a b c≤6*L a b:=p.1.1.1.1.1.1.1.1.1.1.1.2
  exact (False.elim (by omega))
#print axioms onlyHigh
#print axioms sharedAll
#print axioms throughSixAll
end RectangularH3.Upper.Link
