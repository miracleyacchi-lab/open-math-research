import JoinedV1270
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open scoped Nat BigOperators
namespace RectangularH3.DotIntegrationAudit2039
open Reduction980
abbrev S : Scope := U2Sector40.trim1112 (tail1098 U2Sector40.bounds1086 U2Sector40.region1086 U2Sector40.further1094)
abbrev R : Prop := secondPort1113 (after1267 S)
abbrev FA : Prop := Box193 (box1160 done1275 (box1160 done1161 pendingFA))
abbrev FB : Prop := Box193 (box1160 done1275 (box1160 done1161 pendingFB))
theorem finite1275_literal : finite1275 = (FA ∧ FB) := rfl
theorem originalSecond_exact : originalSecond ↔ R := Unified269.second1270
theorem exactRoot1275 : H3Exact ↔ R ∧ (FA ∧ FB) := Unified269.exact1275
theorem officialRoot1275 : Upper.Ridge.Verified950.H3 ↔ R ∧ (FA ∧ FB) := Unified269.official1275
-- This is only a conditional bridge; never count it as an unconditional final proof.
theorem closeFrom1275 (u : originalSecond) (fa : FA) (fb : FB) : H3Exact :=
  exactRoot1275.mpr ⟨originalSecond_exact.mp u, ⟨fa,fb⟩⟩
-- Literal declaration copied from official e14cfa345c4ce68b585750a8d302e50e45d18b4e,
-- historical extract blob 04eebb5b4291ec8db65bfff38abca731e1e04bad.
def literalOfficialH3 : Prop := ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))
theorem currentExactLiteral : H3Exact = literalOfficialH3 := rfl
theorem currentOfficialLiteral : Upper.Ridge.Verified950.H3 = literalOfficialH3 := rfl
#print axioms finite1275_literal
#print axioms originalSecond_exact
#print axioms exactRoot1275
#print axioms officialRoot1275
#print axioms closeFrom1275
#print axioms currentExactLiteral
#print axioms currentOfficialLiteral
end RectangularH3.DotIntegrationAudit2039
