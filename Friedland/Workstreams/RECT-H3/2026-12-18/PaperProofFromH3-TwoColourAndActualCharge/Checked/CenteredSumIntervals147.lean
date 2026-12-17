import CenteredMaskChoice
import Mathlib.Data.List.Perm.Basic

namespace RectangularH3.Centered.MaskChoice

def Has147 (ws : List Nat) (n : Nat) : Prop := (bits ws).testBit n = true
instance (ws : List Nat) (n : Nat) : Decidable (Has147 ws n) := by
  unfold Has147
  infer_instance

theorem has147_enc (ws : List Nat) (n : Nat) :
    Has147 ws n ↔ ∃ bs, Encodes ws bs n := by
  unfold Has147
  rw [bit_eq_reachable]
  exact sound_complete ws n

theorem has147_cons (w : Nat) (ws : List Nat) (n : Nat) :
    Has147 (w::ws) n ↔ Has147 ws n ∨ (w ≤ n ∧ Has147 ws (n-w)) := by
  simp only [Has147,bits,Nat.testBit_or,Nat.testBit_shiftLeft,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]

theorem has147_shift (ws : List Nat) (w n : Nat) (h : Has147 ws n) :
    Has147 (w::ws) (w+n) :=
  (has147_cons w ws _).mpr (Or.inr ⟨by omega,by simpa using h⟩)

theorem has147_add_interval {ws : List Nat} {l u w : Nat}
    (h : ∀ x, l ≤ x → x ≤ u → Has147 ws x) (hg : l+w ≤ u+1)
    (x : Nat) (hl : l ≤ x) (hu : x ≤ u+w) : Has147 (w::ws) x := by
  apply (has147_cons w ws x).mpr
  by_cases hx : x ≤ u
  · exact Or.inl (h x hl hx)
  · exact Or.inr ⟨by omega,h (x-w) (by omega) (by omega)⟩

theorem has147_perm {xs ys : List Nat} (h : xs.Perm ys) (n : Nat) :
    Has147 xs n ↔ Has147 ys n := by
  induction h generalizing n with
  | nil => rfl
  | cons a h ih =>
    simp only [has147_cons,ih]
  | swap a b l =>
    simp only [has147_cons]
    constructor <;> intro h
    · rcases h with (h|⟨hb,h⟩)
      · rcases h with (h|⟨ha,h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨ha,Or.inl h⟩
      · rcases h with (h|⟨ha,h⟩)
        · exact Or.inl (Or.inr ⟨hb,h⟩)
        · exact Or.inr ⟨by omega, Or.inr ⟨by omega, by
            grind only [Nat.sub_sub,Nat.add_comm]⟩⟩
    · rcases h with (h|⟨ha,h⟩)
      · rcases h with (h|⟨hb,h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨hb,Or.inl h⟩
      · rcases h with (h|⟨hb,h⟩)
        · exact Or.inl (Or.inr ⟨ha,h⟩)
        · exact Or.inr ⟨by omega, Or.inr ⟨by omega, by
            grind only [Nat.sub_sub,Nat.add_comm]⟩⟩
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ n).trans (ih₂ n)

theorem has147_all_terms (ws : List Nat) : Has147 ws ws.sum := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    simpa only [List.sum_cons] using has147_shift ws w ws.sum ih

theorem has147_zero (ws : List Nat) : Has147 ws 0 := by
  induction ws with
  | nil => decide
  | cons w ws ih => exact (has147_cons _ _ _).mpr (Or.inl ih)

theorem has147_complement {ws : List Nat} {n : Nat} (h : Has147 ws n) :
    Has147 ws (ws.sum-n) := by
  obtain ⟨bs,hb⟩ := (has147_enc ws n).mp h
  have go {xs : List Nat} {bs : List Bool} {v : Nat} (hh : Encodes xs bs v) :
      ∃ bs', Encodes xs bs' (xs.sum-v) ∧ v≤xs.sum := by
    induction hh with
    | nil => exact ⟨[],.nil,by decide⟩
    | @skip w ws bs n hh ih =>
      obtain ⟨bs',hh',hle⟩ := ih
      exact ⟨true::bs',by
        rw [List.sum_cons, show w + ws.sum - n = w + (ws.sum - n) by omega]
        exact .take hh',by simp; omega⟩
    | @take w ws bs n hh ih =>
      obtain ⟨bs',hh',hle⟩ := ih
      exact ⟨false::bs',by
        simpa only [List.sum_cons,Nat.add_sub_add_left] using Encodes.skip (w:=w) hh',
        by simp; omega⟩
  obtain ⟨bs',hb',_⟩ := go hb
  exact (has147_enc _ _).mpr ⟨bs',hb'⟩

/-- Extend one existing covered interval by each small remaining token.
The same length threshold is enough after every addition. -/
theorem has147_append_interval {xs ys : List Nat} {l u : Nat}
    (h : ∀ n, l≤n → n≤u → Has147 ys n)
    (small : ∀ x ∈ xs, l+x≤u+1) :
    ∀ n, l≤n → n≤u+xs.sum → Has147 (xs++ys) n := by
  induction xs with
  | nil => simpa using h
  | cons w ws ih =>
    have ht := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    have hc := has147_add_interval ht
      (show l+w≤u+ws.sum+1 by have := small w (List.mem_cons_self); omega)
    intro n hn hu
    exact hc n hn (by simp only [List.sum_cons] at hu; omega)

#print axioms has147_perm
#print axioms has147_complement
#print axioms has147_append_interval
end RectangularH3.Centered.MaskChoice
