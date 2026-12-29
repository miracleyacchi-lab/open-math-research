import Root949
namespace RectangularH3.Upper.Ridge.Verified950
open Backwards107 Backwards107.YearEnd
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 165000

def H3 : Prop := ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def RootPortFourth198 (P : Scope) : Prop :=
  (∀ {a b c}, Strict a b c → ScopeRankTopGuard0711 P a b c → L a b+5≤c →
    3*b<deficit a b c → 48≤a → ¬PaperPencil.highAllNatGate0218 a b c (expected a b c) → CurrentP71.hard a b c (expected a b c) → GridSpan a b c (expected a b c))

theorem exactStatement : RectangularH3.H3Exact=H3:=rfl
theorem originalFourth : Backwards107.YearEnd.RootPortFourth198=RootPortFourth198:=rfl
theorem closed (P:Scope) : RootPortFourth198 P:=fourth949 P
theorem eliminate {P:Scope} {U2 FA FB FC:Prop}
    (original : H3Exact ↔ U2 ∧ RootPortFourth198 P ∧ FA ∧ FB ∧ FC) :
    H3 ↔ U2 ∧ FA ∧ FB ∧ FC :=
  original.trans (dropFourth949 (P:=P))

theorem project {P:Scope} {U2 FA FB FC:Prop}
    (original : H3Exact ↔ U2 ∧ RootPortFourth198 P ∧ FA ∧ FB ∧ FC) :
    H3Exact ↔ U2 ∧ FA ∧ FB ∧ FC :=
  original.trans (dropFourth949 (P:=P))
#print axioms exactStatement
#print axioms originalFourth
#print axioms closed
#print axioms project
#check eliminate
#print axioms eliminate
end RectangularH3.Upper.Ridge.Verified950
