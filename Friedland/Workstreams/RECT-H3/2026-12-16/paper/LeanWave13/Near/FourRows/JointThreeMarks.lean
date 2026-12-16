import MarkTransport
import YSpanOpen
import HOpen

namespace RectangularH3.OneSided
open MvPolynomial
open scoped Matrix BigOperators
noncomputable section
variable {T P : Type*} [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P]

def MarkKills (es : Fin 3 → Coord T ≃ P)
    (s : Option P → ℂ) (lam : P → ℂ) (v : SharedVar P → ℂ) : Prop :=
  ∀ k (f : P → ℂ),
    (∀ i, sharedDot (sharedY v (es k (0,i))) f = 0) →
    (∀ i, sharedDot (fun p => lam p * sharedY v (es k (0,i)) p) f = 0) →
    (∀ i, ∑ j, (sharedV v j - sharedV v (some (es k (0,i)))) /
        (s j - s (some (es k (0,i)))) * sharedDot (sharedRel v j) f = 0) →
    f=0

omit [DecidableEq P] in
theorem shared_mark_kills (es : Fin 3 → Coord T ≃ P)
    (s : Option P → ℂ) (hs : Function.Injective s) (lam : P → ℂ)
    (hlam : Function.Injective lam) : Contact.Generic (MarkKills es s lam) := by
  apply (shared_regular_marks es s hs lam hlam).mono
  intro v hv k f h0 h1 h2
  let e := es k
  have hm : (f ∘ e) = 0 := by
    apply hv k
    rw [Matrix.mulVec_zero]
    funext ⟨d,i⟩
    obtain ⟨a,b,c⟩ := mark_eqs e v s lam f i
    fin_cases d
    · exact a.trans (h0 i)
    · exact b.trans (h1 i)
    · exact c.trans (h2 i)
  funext p
  obtain ⟨i,rfl⟩ := e.surjective p
  exact congrFun hm i

/-- The independent G, H and middle-span witnesses meet on a single
literal middle/voice chart. No assumption says that any one witness
must pass a different block's test. -/
theorem joint_three_mark_chart (es : Fin 3 → Coord T ≃ P)
    (s : Option P → ℂ) (hs : Function.Injective s) (lam : P → ℂ)
    (hlam : Function.Injective lam) (color : P → Fin 2)
    (hH : ∃ x, HKills color s x) :
    ∃ x, MarkKills es s lam x ∧ HKills color s x ∧
      Submodule.span ℂ (Set.range (sharedRel x)) = ⊤ := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact ((shared_mark_kills es s hs lam hlam).and
    ((h_open color s hH).and shared_y_span)).nonempty

#print axioms joint_three_mark_chart
end
end RectangularH3.OneSided
