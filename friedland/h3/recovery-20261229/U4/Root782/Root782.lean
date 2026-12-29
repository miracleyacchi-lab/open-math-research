import Pin781
namespace RectangularH3.Upper.Ridge
open Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 140000
variable {a b c s : ℕ}

theorem width782 (hs:8≤s) (ht:s≤21) (xx:a<21*(s+1)) (ab:a≤b) (short:b<Fine.cut s) :
    a≤377 ∧ b≤412 ∧ a+b≤789 := by
  have bound:Fine.cut s≤413:=(Fine.small778 hs (by omega)).2.1
  by_cases h:s≤17
  · omega
  have x:Fine.cut s≤327:=by
    have z:18≤s:=by omega
    interval_cases s <;> decide
  omega

def final782 (P:Scope):Scope:=fun a b c=>final772 P a b c ∧ narrow781 a b c

theorem bounds782 {P:Scope} (ha:48≤a) (ab:a≤b) (p:final782 P a b c) :
    P a b c ∧ band772 a b c ∧ narrow781 a b c ∧ a≤377 ∧ b≤412 ∧ c≤17313 := by
  have m:=p.1.1.2.1.1
  have ll:L a b+2=a+b:=by unfold L;omega
  have t:deficit a b c/L a b≤(deficit a b c+72)/L a b:=Nat.div_le_div_right (by omega)
  have z:=m.1.2.1
  have top:=m.2.2.1
  have w:=width782 p.2.1 p.2.2.1 (by omega) ab p.2.2.2.1
  have p0:=bounds772 ha ab p.1
  exact ⟨p0.1,p0.2.1,p.2,w.1,w.2.1,by omega⟩

theorem reduced782 (P:Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final782 P) := by
  refine (reduced772 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  by_contra bad
  have band:=(bounds772 ha st.ordered₁ p.1).2.1
  exact bad (w st ⟨⟨p.1,pin781 st ha lo band bad⟩,p.2⟩ lo gap ha nh hard)

theorem official782 : RootPortFourth198 (fun a b c =>
    ¬(band772 a b c ∧ narrow781 a b c ∧ a≤377 ∧ b≤412 ∧ c≤17313)) := by
  apply (reduced782 _).mpr
  intro a b c st p _ _ ha
  obtain ⟨neg,facts⟩:=bounds782 ha st.ordered₁ p.1
  exact (neg facts).elim
#print axioms bounds782
#print axioms reduced782
#print axioms official782
end RectangularH3.Upper.Ridge
