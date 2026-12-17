import PaperSixFlagAccount88
import PaperFibreChartBound88

/-! The formal terminal for the joint marker/support incidence count.
Geometric inputs are explicit: actual chart coverage and dense fibres,
not an assertion that an infinitesimal flag lift is automatic. -/
namespace RectangularH3.Paper
open MvPolynomial
universe u
variable {K A B C₀ : Type u} [Field K] [Infinite K]
  [Fintype A] [Fintype B] [Fintype C₀]

theorem six_incidence_terminal88
    (b₀ E z g q p r c n count w : ℕ)
    (hw : w≤b₀+10) (hg : g+w=z) (hn : 1≤n) (hp : p≤z)
    (hbranch : p=z ∨ p=c)
    (hcount : count+6*(b₀+10)*g =
      Fintype.card (SixCell76 b₀)*E+z*(E-z)+6*g*(z-g))
    (hrecord : Fintype.card (SixCell76 b₀)*E ≤ count)
    (hjet : q+c*p = n+r*w)
    (hA : Fintype.card A = Fintype.card (SixCell76 b₀)*E)
    (hB : Fintype.card B = q)
    (U : Set (A → K)) (T : C₀ → Set ((A ⊕ B) → K))
    (hU : PolynomialDense88 U)
    (hF : ∀ x ∈ U, ∃ k, PolynomialDense88 {y : B → K | Sum.elim x y ∈ T k})
    (I S : C₀ → Type u) [∀ k, Fintype (I k)] [∀ k, CommRing (S k)] [∀ k, Algebra K (S k)]
    (emb : ∀ k, S k →ₐ[K] FractionRing (MvPolynomial (I k) K))
    (hemb : ∀ k, Function.Injective (emb k))
    (f : ∀ k, (A ⊕ B) → S k)
    (charts : ∀ k, ∀ x ∈ T k, ∃ ev : S k →ₐ[K] K, x = ev ∘ f k)
    (hsize : ∀ k, Fintype.card (I k) ≤ count + p*(z-p)) :
    6*(b₀+10-w)*g + (1+r*w-c*z) ≤ z*(E-z) := by
  obtain ⟨k,hk⟩ := finite_fibre_chart_bound88 U T hU hF I S emb hemb f charts
  have hfree := hk.trans (hsize k)
  rw [hA,hB] at hfree
  exact six_flag_account88 b₀ E z g q p r c n count w hw hg hn hp hbranch hcount hrecord
    hfree hjet

#print axioms six_incidence_terminal88
end RectangularH3.Paper
