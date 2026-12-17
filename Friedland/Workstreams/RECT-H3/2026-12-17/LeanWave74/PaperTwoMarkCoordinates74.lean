import Mathlib.LinearAlgebra.StdBasis
namespace RectangularH3.Paper
section
variable {K : Type*} [Field K]

def tailCell74 {a b : ℕ} (ha : 2≤a) (hb : 2≤b)
    (p : Fin (a-2) × Fin (b-2)) : Fin a × Fin b :=
  (⟨p.1.val+2,by have := p.1.isLt; omega⟩,
   ⟨p.2.val+2,by have := p.2.isLt; omega⟩)

theorem coordinate_product74 {a b : ℕ} (p q : Fin a × Fin b) :
    (Pi.single p (1:K) : Fin a × Fin b → K) q =
      (Pi.single p.1 (1:K) : Fin a → K) q.1 *
        (Pi.single p.2 (1:K) : Fin b → K) q.2 := by
  by_cases h1 : q.1 = p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [Pi.single_apply, Prod.ext_iff, h1,h2]

theorem two_cross_tail_span74 {a b : ℕ} (ha : 2≤a) (hb : 2≤b) :
    Submodule.span K
      ({v : Fin a × Fin b → K | ∃ p : Fin a × Fin b,
          (p.1.val<2 ∨ p.2.val<2) ∧ v=Pi.single p 1} ∪
        Set.range (fun p : Fin (a-2) × Fin (b-2) =>
          (Pi.single (tailCell74 ha hb p) (1:K) : Fin a × Fin b → K))) = ⊤ := by
  apply top_unique
  have hh : (fun p : Fin a × Fin b => (Pi.single p (1:K) : Fin a × Fin b → K)) =
      ⇑(Pi.basisFun K (Fin a × Fin b)) := by
    funext p
    rw [Pi.basisFun_apply]
  have he : Submodule.span K
      (Set.range (fun p : Fin a × Fin b => (Pi.single p (1:K) : Fin a × Fin b → K)))=⊤ := by
    rw [hh]
    exact (Pi.basisFun K (Fin a × Fin b)).span_eq
  rw [← he]
  apply Submodule.span_le.2
  rintro _ ⟨p,rfl⟩
  apply Submodule.subset_span
  by_cases hp : p.1.val<2 ∨ p.2.val<2
  · exact Or.inl ⟨p,hp,rfl⟩
  · right
    let q : Fin (a-2) × Fin (b-2) :=
      (⟨p.1.val-2,by have := p.1.isLt; omega⟩,
       ⟨p.2.val-2,by have := p.2.isLt; omega⟩)
    have hq : tailCell74 ha hb q=p := by
      apply Prod.ext
      · apply Fin.ext
        change p.1.val-2+2=p.1.val
        omega
      · apply Fin.ext
        change p.2.val-2+2=p.2.val
        omega
    exact ⟨q,congrArg (fun z => (Pi.single z (1:K) : Fin a × Fin b → K)) hq⟩
end
#print axioms two_cross_tail_span74
end RectangularH3.Paper
