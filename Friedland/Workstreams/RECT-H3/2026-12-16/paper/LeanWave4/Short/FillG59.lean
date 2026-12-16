import TiltG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators

def unitCol {I : Type*} [DecidableEq I] (i : I) : I → ℂ := fun j => if j=i then 1 else 0

/-- Exact coordinate completion of the surviving strips, after choosing
each incident label at one independent coordinate and then assigning
one free difference column to each unoccupied coordinate. -/
theorem fill_rows (b c d q : ℕ) (h : b-d+(c-d) ≤ q) :
    ∃ y : Fin d → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
      ∃ u : Fin q → Fin b → ℂ, ∃ v : Fin q → Fin c → ℂ,
        ∀ (Y : Fin b → ℂ) (Z : Fin c → ℂ), ∃ α β : Fin d → ℂ, ∃ γ : Fin q → ℂ,
          (∀ j, Y j = (∑ s, α s * y s j) + ∑ t, γ t * u t j) ∧
          (∀ l, Z l = (∑ s, β s * z s l) + ∑ t, γ t * v t l) := by
  classical
  let I : Fin (b-d) ⊕ Fin (c-d) ↪ Fin q :=
    (Fintype.equivFinOfCardEq (n := b-d+(c-d)) (by simp)).toEmbedding.trans
      (Fin.castLEEmb h)
  let y (s : Fin d) (j : Fin b) : ℂ := if s.val=j.val then 1 else 0
  let z (s : Fin d) (l : Fin c) : ℂ := if s.val=l.val then 1 else 0
  let u (t : Fin q) (j : Fin b) : ℂ :=
    if hj : d ≤ j.val then if t=I (.inl ⟨j.val-d,by omega⟩) then 1 else 0 else 0
  let v (t : Fin q) (l : Fin c) : ℂ :=
    if hl : d ≤ l.val then if t=I (.inr ⟨l.val-d,by omega⟩) then 1 else 0 else 0
  refine ⟨y,z,u,v,?_⟩
  intro Y Z
  let H : Fin (b-d) ⊕ Fin (c-d) → ℂ :=
    Sum.elim (fun x => Y ⟨x.val+d,by have := x.isLt; omega⟩)
      (fun x => Z ⟨x.val+d,by have := x.isLt; omega⟩)
  let γ := Function.extend I H (fun _ => (0 : ℂ))
  have hg (i) : γ (I i) = H i := Function.Injective.extend_apply I.injective _ _ _
  let α (s : Fin d) := if hs : s.val<b then Y ⟨s.val,hs⟩ else 0
  let β (s : Fin d) := if hs : s.val<c then Z ⟨s.val,hs⟩ else 0
  refine ⟨α,β,γ,?_,?_⟩
  · intro j
    by_cases hj : j.val < d
    · have h' : ¬ d ≤ j.val := by omega
      have hh (s : Fin d) : s.val=j.val ↔ s=⟨j.val,hj⟩ := by constructor <;> intro he; exact Fin.ext he; exact congrArg Fin.val he
      simp [y,u,h',hh,α,j.isLt]
    · have h' : d ≤ j.val := by omega
      have hx (s : Fin d) : s.val ≠ j.val := by have := s.isLt; omega
      simp [y,u,h',hx,hg,H]
  · intro l
    by_cases hl : l.val < d
    · have h' : ¬ d ≤ l.val := by omega
      have hh (s : Fin d) : s.val=l.val ↔ s=⟨l.val,hl⟩ := by constructor <;> intro he; exact Fin.ext he; exact congrArg Fin.val he
      simp [z,v,h',hh,β,l.isLt]
    · have h' : d ≤ l.val := by omega
      have hx (s : Fin d) : s.val ≠ l.val := by have := s.isLt; omega
      simp [z,v,h',hx,hg,H]

#print axioms fill_rows
end
end RectangularH3.G59
