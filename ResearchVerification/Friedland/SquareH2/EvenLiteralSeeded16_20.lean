import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Rank0
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Rank1
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Rank2
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Rank3
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Rank4
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Rank5
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Rank6
import ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20Rank7

namespace ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20

open EvenSeededReduced SquareWidthAnchors
open EvenLiteralCertificate GroupedPolynomialAssembly MvPolynomial

theorem square_20 : BoundedSquare 16 20 := by
  have H : ∀ b : Fin 8, ∃ v : P (Fin (2*8)) (Fin plan.m) (Fin plan.m) (Fin plan.r) ℕ → ℂ,
      Function.Surjective ((localMatrix (J:=Fin plan.m) (C:=Fin plan.m) (block (s:=8))
        (owner (layout plan)) (group (layout plan))
        (fun t : Fin plan.r => (scale (layout plan) t:ℂ)) b.val).map (eval v)).mulVec := by
    intro b
    fin_cases b
    · exact EvenReducedCertificate.local_surj (layout plan) reduced0 (0 : Fin 8)
        (by decide) (by decide) normalized0 covers0 checked0
    · exact EvenSeededLiteral.local_surj (layout plan) (EvenSeededLiteral.makeData plan 1 (by decide) (by decide))
        (1 : Fin 8) (by decide) checked1
    · exact EvenSeededLiteral.local_surj (layout plan) (EvenSeededLiteral.makeData plan 2 (by decide) (by decide))
        (2 : Fin 8) (by decide) checked2
    · exact EvenSeededLiteral.local_surj (layout plan) (EvenSeededLiteral.makeData plan 3 (by decide) (by decide))
        (3 : Fin 8) (by decide) checked3
    · exact EvenSeededLiteral.local_surj (layout plan) (EvenSeededLiteral.makeData plan 4 (by decide) (by decide))
        (4 : Fin 8) (by decide) checked4
    · exact EvenSeededLiteral.local_surj (layout plan) (EvenSeededLiteral.makeData plan 5 (by decide) (by decide))
        (5 : Fin 8) (by decide) checked5
    · exact EvenSeededLiteral.local_surj (layout plan) (EvenSeededLiteral.makeData plan 6 (by decide) (by decide))
        (6 : Fin 8) (by decide) checked6
    · exact EvenSeededLiteral.local_surj (layout plan) (EvenSeededLiteral.makeData plan 7 (by decide) (by decide))
        (7 : Fin 8) (by decide) checked7
  have Hb : ∀ i : Fin (2*8),block i<8 := by
    intro i
    unfold block
    have hi := i.isLt
    omega
  have hs := GroupedPolynomialAssembly.assemble 8 (block (s:=8)) (owner (layout plan))
    (group (layout plan)) (fun t : Fin plan.r => (scale (layout plan) t:ℂ)) Hb H
  have he : plan.r=SquareWidthAnchors.expected (2*8) plan.m := by decide
  rw [he] at hs
  exact GenericSquareGrowth.bounded_of_spans _ _ hs

#print axioms square_20

end ResearchVerification.Friedland.SquareH2.EvenLiteralSeeded16_20
