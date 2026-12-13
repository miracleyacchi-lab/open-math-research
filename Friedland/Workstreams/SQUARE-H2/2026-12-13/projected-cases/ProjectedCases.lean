import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionProjectedBorder
namespace ResearchVerification.Friedland.SquareH2
namespace CompleteCoverage
def literal : Array (ℕ × ℕ) := #[(23,26),(21,23),(23,24),(21,26),(22,25),(18,26),(23,23),(15,26),(20,21),(18,21),(18,28),(17,35),(19,23),(22,26),(20,20),(20,34),(14,22),(12,71),(17,18),(14,15),(12,45),(14,17),(15,15),(15,17),(12,46),(14,18),(14,20),(14,21),(12,12),(14,23),(12,14),(12,70),(14,26),(12,33),(10,76),(12,25),(12,26),(16,20),(10,36),(10,77),(14,14),(10,16),(10,37),(12,146),(14,16),(10,24),(10,23),(12,17),(12,34),(8,15),(10,10),(12,145),(8,34),(10,17),(8,16),(8,9),(8,10),(8,33),(9,10),(9,12),(9,18),(9,41),(9,217),(11,11),(11,15),(11,17),(11,23),(11,31),(11,60),(11,144),(13,13),(13,15),(13,17),(13,18),(13,20),(13,24),(13,30),(13,36),(13,48),(13,83),(13,153),(13,781),(9,9),(9,11),(9,15),(9,21),(9,28),(9,70),(11,12),(11,16),(11,20),(11,26),(11,36),(11,45),(11,85),(11,441),(13,14),(13,16),(13,19),(13,23),(13,27),(13,33),(13,41),(13,55),(13,66),(13,108),(13,258)]
end CompleteCoverage
namespace ExactAssembly
open SquareWidthAnchors
def LiteralInputs : Prop :=
  ∀ i : Fin 107,BoundedSquare (CompleteCoverage.literal[i.val]?.getD (0,0)).1
    (CompleteCoverage.literal[i.val]?.getD (0,0)).2

end ExactAssembly
namespace ProjectedCases

open SquareWidthAnchors LiteralParameterGlue LiteralAdaptedEquations ProjectedHead
open ProjectedBorder CompleteCoverage
local instance primeInst : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

def CoreCertificate (a m : ℕ) : Prop :=
  2 ≤ a ∧ ∃ q h k : ℕ, m=q*2+h ∧ expected a m=q*a+k ∧
    ∃ A : Data ℤ a q h k,
    ∃ C : ∀ b, Chart (mapData (Int.castRingHom (ZMod 1009)) A) b,
    ∃ e : Fin k → Fin a, CoordinateMarks (mapData (Int.castRingHom (ZMod 1009)) A) e ∧
    ∃ S : ∀ b, Pivots (C b) e,
      ∀ v, (coreMatrix (mapData (Int.castRingHom (ZMod 1009)) A)).mulVec v=0 →
        (∀ b, Rows (C b) e v (fill (C b) v (recover (S b) v))) → v=0

theorem grid {a m : ℕ} (w : CoreCertificate a m) : BoundedSquare a m := by
  obtain ⟨ha,q,h,k,hm,hr,A,C,e,he,S,H⟩ := w
  exact bounded_of_core a m q h k ha hm hr A C e he S H

def LiteralCertificates : Prop :=
  ∀ i : Fin 107, CoreCertificate (literal[i.val]?.getD (0,0)).1
    (literal[i.val]?.getD (0,0)).2

theorem literal_inputs (L : LiteralCertificates) :
    ∀ i : Fin 107, BoundedSquare (literal[i.val]?.getD (0,0)).1
      (literal[i.val]?.getD (0,0)).2 :=
  fun i => grid (L i)


theorem to_literal (L : LiteralCertificates) : ExactAssembly.LiteralInputs :=
  literal_inputs L

#print axioms grid
#print axioms literal_inputs
#print axioms to_literal
end ProjectedCases
end ResearchVerification.Friedland.SquareH2
