import ThirdG8OriginalStarPlacement0245
import ThirdG9SpecialStarPlacement
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section
variable {B U : Type*} {s : ℕ}

/-- Interpret the original placement's injective donor labels in their
actual chronological fibres. Selecting a degree d picks the precise
original label with d later labels in that fibre. -/
def g8_original_slots_of_injection0245 (part : ℕ → B) (e : U ↪ B)
    (deg : U → ℕ) (fit : ∀ u, deg u < g8LiteralFibreLength0245 s part (e u)) :
    G8OriginalStarPlacement0245 s part := by
  classical
  intro b
  exact if h : ∃ u, e u=b then
    some ⟨g8LiteralFibreLength0245 s part b-1-deg (Classical.choose h),by
      have hh := fit (Classical.choose h)
      rw [Classical.choose_spec h] at hh
      omega⟩
  else none

theorem g8_original_injected_degree0245 (part : ℕ → B) (e : U ↪ B)
    (deg : U → ℕ) (fit : ∀ u, deg u < g8LiteralFibreLength0245 s part (e u))
    (u : U) :
    (g8_original_star_shape0245 part (g8_original_slots_of_injection0245 part e deg fit) (e u)).degree =
      deg u := by
  classical
  have h : ∃ v, e v=e u := ⟨u,rfl⟩
  have hEq : Classical.choose h = u := e.injective (Classical.choose_spec h)
  simp only [g8_original_star_shape0245,g8_original_slots_of_injection0245,dif_pos h,
    G8SingleStarFibre0245.degree,hEq]
  have hh := fit u
  omega

theorem g8_original_unselected_degree0245 (part : ℕ → B) (e : U ↪ B)
    (deg : U → ℕ) (fit : ∀ u, deg u < g8LiteralFibreLength0245 s part (e u))
    (b : B) (hb : ¬∃ u, e u=b) :
    (g8_original_star_shape0245 part (g8_original_slots_of_injection0245 part e deg fit) b).degree =
      0 := by
  classical
  simp [g8_original_star_shape0245,g8_original_slots_of_injection0245,hb,G8SingleStarFibre0245.degree]

/-- Count one weight per original placed star, once across all donor
fibres. In particular, this is not a sum of separately sampled blocks. -/
theorem g8_original_injected_degree_sum0245 [Fintype B] [Fintype U]
    (part : ℕ → B) (e : U ↪ B) (deg : U → ℕ)
    (fit : ∀ u, deg u < g8LiteralFibreLength0245 s part (e u)) :
    (∑ b, (g8_original_star_shape0245 part (g8_original_slots_of_injection0245 part e deg fit) b).degree) =
      ∑ u, deg u := by
  classical
  let sh := g8_original_star_shape0245 part (g8_original_slots_of_injection0245 part e deg fit)
  have hb : (∑ b, (sh b).degree) = ∑ b ∈ Finset.univ.image e, (sh b).degree := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hB
    apply g8_original_unselected_degree0245 part e deg fit b
    rintro ⟨u,hu⟩
    exact hB (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩)
  rw [hb, Finset.sum_image (fun i _ j _ h => e.injective h)]
  exact Finset.sum_congr rfl (fun i _ => g8_original_injected_degree0245 part e deg fit i)

/-- Instantiate the paper's special-source star placement on actual
indexed donor fibres with intact t-sized eligible donors. This exports
the real labelled selector and the original chart flags, not just an
existential scalar mass. The mass equation is the actual ceiling;
its odd case cannot be silently reported as an exact even demand. -/
theorem g9_original_special_placement0245 [Fintype B]
    (part : ℕ → B) (t L q v : ℕ) (eligible : Fin v ↪ B)
    (hEligible : ∀ i, t ≤ g8LiteralFibreLength0245 s part (eligible i))
    (ht : 6≤t) (hL : 4*t≤L) (hq : 1≤q) (hqt : q≤t-2)
    (hv : (L-t+1)/2≤v) :
    ∃ slot : G8OriginalStarPlacement0245 s part,
      let shape := g8_original_star_shape0245 part slot
      (∀ b, g8ActualFibreSelections0134 (s:=s) part (g8_original_star_selector0245 part slot) b =
        (shape b).flags) ∧
      (∀ b, (shape b).legal (max 3 q+1)) ∧
      (∑ b, (shape b).degree) = (q*(L-2*t+q+1)+1)/2 := by
  classical
  -- The old arithmetic placement chooses weights as max(3,q) and its successor
  -- via its explicit proof; use the special-source budget directly to retain
  -- the stated exact upper degree bound.
  let w := max 3 q
  let d := (q*(L-2*t+q+1)+1)/2
  let m := d/w
  let k := d%w
  have hb := special_source_star_budget ht hL hq hqt hv
  change 3≤w ∧ w+1≤t-1 ∧ k≤m ∧ m<v ∧ (m-k)*w+k*(w+1)=d at hb
  obtain ⟨h0,h1,h2,h3,h4⟩ := hb
  let e₀ : Fin (m-k) ⊕ Fin k ↪ Fin v :=
    (finSumFinEquiv.toEmbedding).trans (Fin.castLEEmb (by omega : (m-k)+k≤v))
  let e : Fin (m-k) ⊕ Fin k ↪ B := e₀.trans eligible
  let deg : Fin (m-k) ⊕ Fin k → ℕ := Sum.elim (fun _ => w) (fun _ => w+1)
  have hFit (i) : deg i < g8LiteralFibreLength0245 s part (e i) := by
    have hh := hEligible (e₀ i)
    change t ≤ g8LiteralFibreLength0245 s part (e i) at hh
    cases i <;> simp only [deg,Sum.elim_inl,Sum.elim_inr] <;> omega
  let slot := g8_original_slots_of_injection0245 part e deg hFit
  refine ⟨slot, g8_original_star_shape_flags0245 part slot,?_,?_⟩
  · intro b
    by_cases hb : ∃ i, e i=b
    · obtain ⟨i,rfl⟩ := hb
      have he : ∃ j, e j=e i := ⟨i,rfl⟩
      have hEq : Classical.choose he=i := e.injective (Classical.choose_spec he)
      simp only [g8_original_star_shape0245,slot,g8_original_slots_of_injection0245,dif_pos he,
        G8SingleStarFibre0245.legal,hEq]
      have hf := hFit i
      cases i <;> simp only [deg,Sum.elim_inl,Sum.elim_inr] at * <;> omega
    · simp [g8_original_star_shape0245,slot,g8_original_slots_of_injection0245,hb,
        G8SingleStarFibre0245.legal]
  · rw [g8_original_injected_degree_sum0245 part e deg hFit]
    rw [Fintype.sum_sum_type]
    simp only [deg,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    exact h4

#print axioms g8_original_injected_degree_sum0245
#print axioms g9_original_special_placement0245
end
end RectangularH3.ThirdG9
