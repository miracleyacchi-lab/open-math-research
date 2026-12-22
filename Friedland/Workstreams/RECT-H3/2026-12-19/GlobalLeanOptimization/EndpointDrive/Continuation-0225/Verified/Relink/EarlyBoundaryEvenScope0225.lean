import EvenSmallShortCut0058
import EarlyBoundaryEven0225
namespace RectangularH3.Backwards107

theorem early_boundary_p24_both_odd0225 {a b c : ℕ} (hs : Strict a b c)
    (hl : c=L a b) (hp : scopeAfterEvenSmallShort0058 a b c) :
    a%2=1 ∧ b%2=1 := by
  have h37 : scopeAfterG29D2425660203 a b c :=
    hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have h1104 : scopeAfterA17FifthD9AndD71104 a b c :=
    h37.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hn : ¬allPencilSpareHit0243 a b c :=
    h1104.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2
  have ne : ¬(b%2=0 ∨ a%2=0) := fun he => hn (early_boundary_even_actual_hit0225 hs hl he)
  omega

#print axioms early_boundary_p24_both_odd0225
end RectangularH3.Backwards107
