import VariableRank
namespace ResearchVerification.Friedland.RectH2.VariableWidth
open OrderedPathWitness PoleCompression

def allocation (u d n : ℕ) (b : Fin u) : ℕ :=
  min n (d/u + if b.val<d%u then 1 else 0)

def Test (b c : ℕ) : Prop :=
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  let n := (g+a-1)/a
  let cnt := allocation u d n
  r=5*a+2*g ∧ b=3*a+g ∧ r=4*u+d ∧ c=3*u+d ∧
  0<a ∧ 0<g ∧ 1≤n ∧ a*(n-1)≤g*2 ∧ (∑ i,cnt i)≤d ∧
    a*d≤(∑ i,min g (a*cnt i))+(4*u+d)
instance (b c : ℕ) : Decidable (Test b c) := by unfold Test; dsimp only; infer_instance

theorem by_test (b c : ℕ) (h : Test b c) : BoundedWitness b c (expected b c) := by
  let r := expected b c
  let a := 2*b-r
  let g := 3*r-5*b
  let u := r-c
  let d := 4*c-3*r
  let n := (g+a-1)/a
  let cnt := allocation u d n
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
  apply bounded_of_complex
  apply full_owner_witness
  exact JointWitness.of_slot_data a g u d _ _ _ _ le_rfl h₁ h₂ h₃ h₄
    (slots_variable a g u d n cnt h₅ h₆ h₇ (fun _ => min_le_left _ _) h₈ h₉ h₁₀)

def Covered (b c : ℕ) : Prop :=
  GapBound.Test b c ∨ SlotWidth.Test b c ∨ OuterRange.Test b c ∨ Test b c
instance (b c : ℕ) : Decidable (Covered b c) := by unfold Covered;infer_instance

def Hard (b c : ℕ) : Prop :=
  (b,c)=(34,46) ∨ (b,c)=(35,46) ∨ (b,c)=(36,48) ∨ (b,c)=(37,48)
instance (b c : ℕ) : Decidable (Hard b c) := by unfold Hard;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked :
    ∀ b : Fin 42, ∀ c : Fin 80, 33 ≤ b.val → b.val+2 ≤ c.val →
      c.val<2*(b.val-1) → ¬Hard b.val c.val → Covered b.val c.val := by decide +kernel

theorem through41 (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (hu : b≤41) (he : ¬Hard b c) : BoundedWitness b c (expected b c) := by
  by_cases h : b≤32
  · exact OuterRange.to32 b c hb hs hc h
  by_cases ht : c=b+1
  · subst c;exact bounded_of_complex (AdjacentWidth.adjacent_complex b (by omega))
  rcases checked ⟨b,by omega⟩ ⟨c,by omega⟩ (by change 33≤b;omega) (by change b+2≤c;omega) hc he with h₁|h₂|h₃|h₄
  · exact GapBound.by_test _ _ hb (by omega) hc h₁
  · exact SlotWidth.by_test _ _ h₂
  · exact OuterRange.by_test _ _ h₃
  · exact by_test _ _ h₄

theorem to33 (b c : ℕ) (hb : 5 ≤ b) (hs : b<c) (hc : c<2*(b-1))
    (hu : b≤33) : BoundedWitness b c (expected b c) := by
  apply through41 _ _ hb hs hc (by omega)
  simp only [Hard,Prod.mk.injEq]
  omega

def Remaining : Prop := ∀ b c d : ℕ,34≤b → b+1<c → c<2*b-4 →
    (42≤b ∨ Hard b c) → 4*b+12 ≤ (3*(c-b)+1)*(c-b-1) →
    4*expected b c < (2*b-c)^2 → ¬Covered b c →
    GapBound.Between b (c-b) d → 4*d+5 ≤ c-b → ((c-b)%2=0 → 6*d+6 ≤ c-b) →
    ComplexWitness b c (expected b c)

theorem iff_remaining : H2Exact ↔ Remaining := by
  constructor
  · intro h b c d hb hc hu _ _ _ _ _ _ _
    exact complex_of_bounded (h b c (by omega) (by omega) (by omega))
  · intro h
    apply OuterRange.iff_remaining.mpr
    intro b c d hb hc hu h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    by_cases ht : b≤33
    · exact complex_of_bounded (to33 b c (by omega) (by omega) (by omega) ht)
    by_cases he : 42≤b ∨ Hard b c
    · by_cases hn : Test b c
      · exact complex_of_bounded (by_test b c hn)
      have hbad : ¬Covered b c := by
        unfold Covered
        tauto
      exact h b c d (by omega) hc hu he h₁ h₂ hbad h₆ h₇ h₈
    · push Not at he
      exact complex_of_bounded (through41 b c (by omega) (by omega) (by omega) (by omega) he.2)
end ResearchVerification.Friedland.RectH2.VariableWidth
