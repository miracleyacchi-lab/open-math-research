import ShortLocal

/-! Assemble the independent velocity coordinates of all two-row slots.
This produces the literal critical tangent map and bounded grid for c=L
when at least one of the first two axes is even. -/
namespace RectangularH3.ShortJoint
noncomputable section
open scoped BigOperators

variable {b k : ℕ}

theorem rotate_no_fix (hb : 2 ≤ b) (h : Fin b) : finRotate b h ≠ h := by
  cases b with
  | zero => omega
  | succ n =>
    apply Fin.ne_of_val_ne
    rw [finRotate_apply,Fin.val_add_one]
    by_cases hh : h = Fin.last n
    · subst h; simp only [↓reduceIte,Fin.val_last]; omega
    · simp only [hh,↓reduceIte]; omega

/-- On the common specialization, every target two-row slice can be
solved. These solutions use disjoint velocity coordinates. -/
theorem all_slots (k : ℕ) (hb : 2 ≤ b) :
    ∃ y : Y b k, ∃ z : Z b k, ∀ s : Slot k, Good s y z :=
  joint (fun s => relabel_good s _ _ (local_good (finRotate b) (rotate_no_fix hb)))

abbrev AIndex (k : ℕ) := Slot k × Bool
abbrev Label (b k : ℕ) := Slot k × Fin b

def factor (t : Label b k) (i : AIndex k) : ℂ :=
  if t.1 = i.1 then graph i.2 t.2 else 0

theorem glued (y : Y b k) (z : Z b k) (h : ∀ s, Good s y z)
    (T : AIndex k → Fin b → Last b k → ℂ) :
    ∃ u : Label b k → AIndex k → ℂ, ∃ v : Label b k → Fin b → ℂ,
      ∃ w : Label b k → Last b k → ℂ,
      ∀ i j l, T i j l = ∑ t : Label b k,
        (u t i * (y t.1 t.2 j * z t.1 t.2 l) +
          factor t i * (v t j * z t.1 t.2 l) + factor t i * (y t.1 t.2 j * w t l)) := by
  choose u v w hu using fun s => h s (fun e j l => T (s,e) j l)
  refine ⟨fun t i => u i.1 t.1 t.2 i.2, fun t j => v t.1 t.2 j, fun t l => w t.1 t.2 l, ?_⟩
  rintro ⟨s,e⟩ j l
  dsimp only
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single s (f := fun t => ∑ i : Fin b,
         factor (t,i) (s,e) * (v t i j * z t i l)) (by
    intro t ht; simp [factor,ht])]
  rw [Fintype.sum_eq_single s (f := fun t => ∑ i : Fin b,
         factor (t,i) (s,e) * (y t i j * w t i l)) (by
    intro t ht; simp [factor,ht])]
  simpa only [factor,↓reduceIte] using hu s e j l

/-- Purely algebraic construction: full critical tangent rank holds for
every 2(k+1) × b × (b+2k), b≥2, with exactly b(k+1) labels. -/
theorem diagonal_planes (b k : ℕ) (hb : 2 ≤ b) :
    ComplexSpan (2*(k+1)) b (b+2*k) (b*(k+1)) := by
  obtain ⟨y,z,h⟩ := all_slots k hb
  let A : AIndex k ≃ Fin (2*(k+1)) :=
    Fintype.equivFinOfCardEq (by simp [AIndex,Slot,Nat.mul_comm])
  let C : Last b k ≃ Fin (b+2*k) :=
    Fintype.equivFinOfCardEq (by simp [Last,Nat.mul_comm])
  let J : Label b k ≃ Fin (b*(k+1)) :=
    Fintype.equivFinOfCardEq (by simp [Label,Slot,Nat.mul_comm])
  refine ⟨fun t i => factor (J.symm t) (A.symm i),
    fun t j => y (J.symm t).1 (J.symm t).2 j,
    fun t l => z (J.symm t).1 (J.symm t).2 (C.symm l), ?_⟩
  intro T
  obtain ⟨u,v,w,hu⟩ := glued y z h (fun i j l => T (A i) j (C l))
  refine ⟨fun t i => u (J.symm t) (A.symm i),
    fun t j => v (J.symm t) j, fun t l => w (J.symm t) (C.symm l), ?_⟩
  intro i j l
  rw [← Equiv.sum_comp J]
  simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hu (A.symm i) j (C.symm l)

theorem diagonal_expected (b k : ℕ) (hb : 2 ≤ b) :
    expected (2*(k+1)) b (b+2*k) = b*(k+1) := by
  have hd : 0 < 2*(k+1)+b+(b+2*k)-2 := by omega
  have hm : 2*(k+1)*b*(b+2*k) = (2*(k+1)+b+(b+2*k)-2)*(b*(k+1)) := by
    rw [show 2*(k+1)+b+(b+2*k)-2 = 2*(b+2*k) by omega]
    ring
  unfold expected
  apply Nat.le_antisymm
  · exact (ceilDiv_le_iff_le_mul hd).2 hm.le
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [← hm]
    exact (ceilDiv_le_iff_le_mul hd).1 (le_refl _)

theorem transpose {a b c r : ℕ} (h : ComplexSpan a b c r) :
    ComplexSpan b a c r := by
  obtain ⟨x,y,z,hs⟩ := h
  refine ⟨y,x,z,?_⟩
  intro T
  obtain ⟨u,v,w,hw⟩ := hs (fun i j l => T j i l)
  refine ⟨v,u,w,?_⟩
  intro i j l
  rw [hw j i l]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem diagonal_left {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (he : Even a) : SpanAt a b (L a b) := by
  obtain ⟨n,hn⟩ := he
  obtain ⟨k,hk⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  have he' : a = 2*(k+1) := by omega
  have hl : L a b = b+2*k := by unfold L; omega
  unfold SpanAt
  rw [hl,he',diagonal_expected b k hb]
  exact diagonal_planes b k hb

theorem diagonal_even {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (he : Even a ∨ Even b) (hc : c = L a b) :
    SpanAt a b c := by
  subst c
  rcases he with h | h
  · exact diagonal_left ha hb h
  · have ht := transpose (diagonal_left hb ha h)
    have hl : L b a = L a b := by unfold L; omega
    have hr : expected b a (L b a) = expected a b (L a b) := by
      unfold expected; rw [hl,Nat.mul_comm b a, Nat.add_comm b a]
    rw [hl] at hr ht
    rw [hr] at ht
    exact ht

theorem diagonal_grid {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (he : Even a ∨ Even b) (hc : c = L a b) :
    GridSpan a b c (expected a b c) :=
  grid_of_complex (diagonal_even ha hb he hc)

#print axioms diagonal_planes
#print axioms diagonal_even
#print axioms diagonal_grid
end
end RectangularH3.ShortJoint
