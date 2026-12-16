import Wave27OptimalClosure
import Early29Thirteen
import Early30Official

namespace RectangularH3.Middle29.Early

def pending31 := outstanding.drop 2

theorem pending_count : pending31.length = 57 := by decide +kernel

def Remaining31 : Prop :=
  ∀ a b c, (a,b,c) ∈ pending31 → GridSpan a b c (expected a b c)

theorem split_outstanding :
    outstanding = (13,18,30) :: (13,24,26) :: pending31 := rfl

theorem grid_except31 {a b c : ℕ} (w : Wing a b) (h : Strict a b c)
    (he : c ≤ L a b + 4) (notListed : (a,b,c) ∉ pending31) :
    GridSpan a b c (expected a b c) := by
  by_cases h₁ : a = 13
  · subst a
    exact thirteen_early_grid h w.2.2.2 he
  apply grid_except w h he
  rw [split_outstanding,List.mem_cons,List.mem_cons]
  rintro (k|k|k)
  · exact h₁ (congrArg Prod.fst k)
  · exact h₁ (congrArg Prod.fst k)
  · exact notListed k

theorem remaining31_iff : Remaining ↔ Remaining31 := by
  constructor
  · intro h a b c hk
    exact h a b c (List.mem_of_mem_drop (i:=2) (l:=outstanding) hk)
  intro h a b c hk
  by_cases hit : (a,b,c) ∈ pending31
  · exact h a b c hit
  obtain ⟨w,hs,he⟩ := of_literal hk
  exact grid_except31 w hs he hit

theorem thirteen_iff_deficit {b : ℕ} (w : Wing 13 b) :
    (∀ c, Strict 13 b c → GridSpan 13 b c (expected 13 b c)) ↔
      DeficitEnds 13 b := by
  rw [wing_iff_endpoints w]
  exact ⟨And.right,fun h => ⟨thirteen w,h⟩⟩

theorem official_iff_57 :
    H3Exact ↔ Remaining31 ∧ (∀ a b, Wing a b → DeficitEnds a b) ∧
      (∀ a b, ¬ Wing a b → ∀ c, Strict a b c → GridSpan a b c (expected a b c)) := by
  rw [official_iff_list,remaining31_iff]

#print axioms pending_count
#print axioms grid_except31
#print axioms thirteen_iff_deficit
#print axioms official_iff_57
end RectangularH3.Middle29.Early

namespace RectangularH3.SubmissionWave26
open SubmissionWave21 SubmissionWave22 Middle29 Middle29.Early
open SplitBatch27.Upper35

/-- A checked, pointwise disjunction. No unresolved claim is an arm. -/
def WingGate31 (a b c : ℕ) : Prop :=
  Strict a b c ∧ Wing a b ∧
    ((c ≤ L a b + 4 ∧ (a,b,c) ∉ pending31) ∨
     (L a b + 5 ≤ c ∧ (c + 6 ≤ 2*L a b ∨ 3*b < deficit a b c)) ∨
     deficit a b c ≤ L a b + 2 ∨
     (let t := plateauTop a b (expected a b c) (Upper a b - 1)
      simple a b t = true ∨ ShortPencil.Wide.Certified a b t))

theorem wing_gate_grid31 {a b c : ℕ} (h : WingGate31 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨hs,w,branch⟩
  rcases branch with ⟨he,hn⟩ | ⟨he,hp⟩ | hd | top
  · exact grid_except31 w hs he hn
  · exact Middle29.interior w c hs he hp
  · exact through_two w.1 hs hd
  have hu := hs.upper
  have hcap : c ≤ Upper a b - 1 := by omega
  have ht := strict_plateauTop_of_cap hs hcap (by omega)
  apply grid_from_plateauTop hs hcap
  apply complex_of_grid
  dsimp only at top
  rcases top with hq | hw
  · exact simple_grid ht hq
  · exact ShortPencil.Wide.certified_grid hw

abbrev JoinedWing31 (G : ℕ → ℕ → ℕ → Prop) :=
  ConstructedGate27 (fun a b c => G a b c ∨ WingGate31 a b c)

/-- Preserve the arbitrary small-axis remainder S and an independently
proved selector G; remove checked wing keys from the three large regions. -/
theorem with_wing31 {S : Prop} {G : ℕ → ℕ → ℕ → Prop}
    (sound : ∀ a b c, G a b c → GridSpan a b c (expected a b c))
    (h : H3Exact ↔ (S ∧ NarrowSteiner22 12 ∧ NearCombined22 ∧ LongCombined22)) :
    H3Exact ↔ (S ∧ NarrowMinimal26 (JoinedWing31 G) 12 ∧
      NearMinimal26 (JoinedWing31 G) ∧ LongMinimal26 (JoinedWing31 G)) :=
  with_constructed_gate27 (G:=fun a b c => G a b c ∨ WingGate31 a b c)
    (fun a b c hg => hg.elim (sound a b c) wing_gate_grid31) h

#print axioms wing_gate_grid31
#print axioms with_wing31
end RectangularH3.SubmissionWave26
