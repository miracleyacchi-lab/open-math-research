import PencilRadials
import PencilWitness
import DirectAxes

/-! Attach variable-width pencil blocks to a core of common direct-sum
contacts. Every marked label is in the core of this local witness. The
normal-space form on each attached block is determined by the same
generic pencil condition on the marked first factors. -/
namespace RectangularH3.Packing
open Nodal
noncomputable section

variable {T B R : Type*} [Fintype T] [Fintype B] [Fintype R]
variable {n num : ℕ} (q : Fin num → ℕ)

abbrev MixedLabels (n : ℕ) (q : Fin num → ℕ) (R : Type*) := R ⊕ ((Σ k : Fin num, Aux n (q k)))
abbrev MixedCols (q : Fin num → ℕ) (B : Type*) := B ⊕ ((Σ k : Fin num, Fin (q k+1)))

def mixedX (x : R → Fin (n+3) → ℂ) (p : MixedLabels n q R) : Fin (n+3) → ℂ :=
  p.elim x (fun a => pencilX a.2)

def mixedY (y : R → B → ℂ) (p : MixedLabels n q R) (j : MixedCols q B) : ℂ :=
  match p, j with
  | .inl r, .inl u => y r u
  | .inr ⟨k,r⟩, .inr ⟨l,u⟩ => if he : l = k then pencilY r (Fin.cast (congrArg (fun n => q n+1) he) u) else 0
  | _, _ => 0

omit [Fintype R] in
theorem mixed_direct (s : T ↪ R) {x : R → Fin (n+3) → ℂ} {y : R → B → ℂ}
    (h : Direct s x y) (hP : ∀ k, PencilIndependent s x (q k+1)) :
    Direct (fun t => Sum.inl (s t)) (mixedX q x) (mixedY q y) := by
  classical
  intro F hF hsum t
  have hcore (t : T) : Ann x y (s t) (fun j i => F t (.inl j) i) := by
    obtain ⟨hr,ha,hb⟩ := hF t
    refine ⟨?_,?_,?_⟩
    · intro r
      have hh := hr (.inl r)
      simpa [Fintype.sum_sum_type,mixedX,mixedY] using hh
    · intro i
      have hh := ha i
      simpa [Fintype.sum_sum_type,mixedY] using hh
    · intro j
      exact hb (.inl j)
  have hz (t : T) := h (fun t j i => F t (.inl j) i) hcore (fun j i => hsum (.inl j) i) t
  have hout (t : T) (k : Fin num) : PencilRadials (fun j i => F t (.inr ⟨k,j⟩) i) := by
    intro p
    have hh := (hF t).1 (.inr ⟨k,p⟩)
    simpa [Fintype.sum_sum_type,Fintype.sum_sigma,mixedY,mixedX,apply_dite,ite_mul] using hh
  have hl (k : Fin num) (t : T) : (fun j i => F t (.inr ⟨k,j⟩) i) = 0 := by
    let w (t : T) (p : PCol (q k+1)) : ℂ :=
      p.elim (F t (.inr ⟨k,0⟩) 2) (fun j => F t (.inr ⟨k,j⟩) 0)
    have he : ∀ t j, w t j = 0 := by
      apply hP k w
      · rintro (j|j)
        · exact hsum (.inr ⟨k,0⟩) 2
        · exact hsum (.inr ⟨k,j⟩) 0
      · intro p j
        have hh := (hF p).2.2 (.inr ⟨k,j⟩)
        change (x (s p) 0 + lamP j * x (s p) 1) * F p (.inr ⟨k,j⟩) 0 +
          x (s p) 2 * F p (.inr ⟨k,0⟩) 2 = 0
        rw [← contract_pencil (hout p k)]
        exact hh
    exact pencil_ext (hout t k) (fun j => he t (some j)) (he t none)
  funext j i
  rcases j with j|⟨k,j⟩
  · exact congrFun (congrFun (hz t) j) i
  · exact congrFun (congrFun (hl k t) j) i

theorem mixed_witness (s : T ↪ R) (hc : ∀ k, Fintype.card T ≤ q k+2)
    (h : ∃ x : R → Fin (n+3) → ℂ, ∃ y : R → B → ℂ, Direct s x y) :
    ∃ x : MixedLabels n q R → Fin (n+3) → ℂ,
      ∃ y : MixedLabels n q R → MixedCols q B → ℂ,
        Direct (fun t => Sum.inl (s t)) x y := by
  classical
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hp (k : Fin num) : ∃ x : R → Fin (n+3) → ℂ, PencilIndependent s x (q k+1) :=
    ⟨testX,pencil_witness s (hc k)⟩
  obtain ⟨g,hg,hh⟩ := ((generic_direct s h).and (Contact.generic_forall (fun k => pencil_generic s (hp k)))).nonempty
  exact ⟨_,_,mixed_direct q s hg hh⟩

end
#print axioms mixed_witness
end RectangularH3.Packing
