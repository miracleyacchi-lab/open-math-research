import PencilRadials
import PencilWitness
import DirectAxes

/-! Attach any number of pencil blocks to a core of common direct-sum
contacts. Every marked label is in the core of this local witness. The
normal-space form on each attached block is determined by the same
generic pencil condition on the marked first factors. -/
namespace RectangularH3.Packing
open Nodal
noncomputable section

variable {T B R : Type*} [Fintype T] [Fintype B] [Fintype R]
variable {n q num : ℕ}

abbrev JointLabels (n q num : ℕ) (R : Type*) := R ⊕ (Fin num × Aux n q)
abbrev JointCols (q num : ℕ) (B : Type*) := B ⊕ (Fin num × Fin (q+1))

def jointX (x : R → Fin (n+3) → ℂ) (p : JointLabels n q num R) : Fin (n+3) → ℂ :=
  p.elim x (fun a => pencilX a.2)

def jointY (y : R → B → ℂ) (p : JointLabels n q num R) (j : JointCols q num B) : ℂ :=
  match p, j with
  | .inl r, .inl u => y r u
  | .inr (k,r), .inr (l,u) => if l = k then pencilY r u else 0
  | _, _ => 0

omit [Fintype R] in
theorem joint_direct (s : T ↪ R) {x : R → Fin (n+3) → ℂ} {y : R → B → ℂ}
    (h : Direct s x y) (hP : PencilIndependent s x (q+1)) :
    Direct (fun t => Sum.inl (s t)) (jointX (q := q) (num := num) x) (jointY y) := by
  classical
  intro F hF hsum t
  have hcore (t : T) : Ann x y (s t) (fun j i => F t (.inl j) i) := by
    obtain ⟨hr,ha,hb⟩ := hF t
    refine ⟨?_,?_,?_⟩
    · intro r
      have hh := hr (.inl r)
      simpa [Fintype.sum_sum_type,jointX,jointY] using hh
    · intro i
      have hh := ha i
      simpa [Fintype.sum_sum_type,jointY] using hh
    · intro j
      exact hb (.inl j)
  have hz (t : T) := h (fun t j i => F t (.inl j) i) hcore (fun j i => hsum (.inl j) i) t
  have hout (t : T) (k : Fin num) : PencilRadials (fun j i => F t (.inr (k,j)) i) := by
    intro p
    have hh := (hF t).1 (.inr (k,p))
    simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,jointY,jointX,ite_mul] using hh
  have hl (k : Fin num) (t : T) : (fun j i => F t (.inr (k,j)) i) = 0 := by
    let w (t : T) (p : PCol (q+1)) : ℂ :=
      p.elim (F t (.inr (k,0)) 2) (fun j => F t (.inr (k,j)) 0)
    have he : ∀ t j, w t j = 0 := by
      apply hP w
      · rintro (j|j)
        · exact hsum (.inr (k,0)) 2
        · exact hsum (.inr (k,j)) 0
      · intro p j
        have hh := (hF p).2.2 (.inr (k,j))
        change (x (s p) 0 + lamP j * x (s p) 1) * F p (.inr (k,j)) 0 +
          x (s p) 2 * F p (.inr (k,0)) 2 = 0
        rw [← contract_pencil (hout p k)]
        exact hh
    exact pencil_ext (hout t k) (fun j => he t (some j)) (he t none)
  funext j i
  rcases j with j|⟨k,j⟩
  · exact congrFun (congrFun (hz t) j) i
  · exact congrFun (congrFun (hl k t) j) i

theorem joint_witness (s : T ↪ R) (hc : Fintype.card T ≤ q+2)
    (h : ∃ x : R → Fin (n+3) → ℂ, ∃ y : R → B → ℂ, Direct s x y) :
    ∃ x : JointLabels n q num R → Fin (n+3) → ℂ,
      ∃ y : JointLabels n q num R → JointCols q num B → ℂ,
        Direct (fun t => Sum.inl (s t)) x y := by
  classical
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hp : ∃ x : R → Fin (n+3) → ℂ, PencilIndependent s x (q+1) :=
    ⟨testX,pencil_witness s hc⟩
  obtain ⟨g,hg,hh⟩ := ((generic_direct s h).and (pencil_generic s hp)).nonempty
  exact ⟨_,_,joint_direct s hg hh⟩

end
#print axioms joint_witness
end RectangularH3.Packing
