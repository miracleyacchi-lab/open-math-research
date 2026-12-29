import Medium771
namespace RectangularH3.Upper.Ridge
open Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option maxRecDepth 150000
variable {a b c : ℕ}

def band772 (a b c : ℕ) : Prop :=
  2*L a b<c+54 ∧ 8*L a b<deficit a b c ∧ deficit a b c+60<23*L a b

def final772 (P : Scope) : Scope := fun a b c =>
  final758 P a b c ∧ deficit a b c+60<23*L a b

theorem bounds772 {P : Scope} (ha:48≤a) (ab:a≤b) (p:final772 P a b c) :
    P a b c ∧ band772 a b c ∧ a≤482 ∧ b≤2915 ∧ c≤74689 := by
  have m:=p.1.2.1.1
  have ll:L a b+2=a+b:=by unfold L;omega
  have t:deficit a b c/L a b<23:=(Nat.div_lt_iff_lt_mul (by omega : 0<L a b)).mpr (by have h:=p.2;omega)
  have ap:=m.1.2.1
  have bp:=m.2.1
  have top:=m.2.2.1
  have z:=Nat.mul_le_mul (show deficit a b c/L a b+5≤27 by omega)
    (show deficit a b c/L a b+5≤27 by omega)
  exact ⟨retains731 P p.1.1,⟨p.1.2.2,p.1.1.2,p.2⟩,by omega,by omega,by omega⟩

theorem reduced772 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final772 P) := by
  refine (reduced758 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  rcases lt_or_ge (deficit a b c+60) (23*L a b) with h|h
  · exact w st ⟨⟨p.1,h⟩,p.2⟩ lo gap ha nh hard
  exact through771 st ha lo h

theorem official772 : RootPortFourth198 (fun a b c =>
    ¬(band772 a b c ∧ a≤482 ∧ b≤2915 ∧ c≤74689)) := by
  apply (reduced772 _).mpr
  intro a b c st p _ _ ha
  obtain ⟨neg,facts⟩:=bounds772 ha st.ordered₁ p.1
  exact (neg facts).elim
#print axioms through771
#print axioms bounds772
#print axioms reduced772
#print axioms official772
end RectangularH3.Upper.Ridge
