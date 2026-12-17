import CenteredCorrection122

/-! A ticket is either an unused ordinary owner or one anchored charge.
The slot matrix and rank proof are outputs, not fields of the ticket. -/
namespace RectangularH3.Centered
open Packet Matrix
noncomputable section
variable {a b c r m n s : ℕ} {L : Motion a r} {g : Fin a} {R : Receiver L b c g}
    {D : Fin m ↪ Fin r} {U : Fin s ↪ Fin r} {A : Fin n ↪ Fin m} {i : Fin n}

inductive Ticket (R : Receiver L b c g) (D : Fin m ↪ Fin r) (U : Fin s ↪ Fin r)
    (A : Fin n ↪ Fin m) (i : Fin n) where
  | ordinary (h : R.hasKey (.inl (D (A i)),.inl (D (A i))))
  | charge (H : Correction R D U A i)

namespace Ticket
def tag : Ticket R D U A i → Fin r
  | .ordinary _ => D (A i)
  | .charge H => (R.packet H.h).i

def uses : Ticket R D U A i → Fin R.p → Prop
  | .ordinary _, _ => False
  | .charge H, h => H.h = h

def valid (T : Ticket R D U A i) (Z : Matrix (Fin m) (Fin (b-s)) ℂ)
    (v : Coords m) : Prop :=
  (∀ j, v (A j) = if i = j then 1 else 0) ∧
  ∀ (y : ListOf r b) (F : Matrix (Fin b) (Fin (b-s)) ℂ),
    QuotientSplit (labels y U) F → labels y D * F = Z →
    R.Origin y (vecMul v (labels y D)) T.tag ∧
      ∀ h, T.uses h → ReadyAt R h y

theorem exists_valid (T : Ticket R D U A i) (Z : Matrix (Fin m) (Fin (b-s)) ℂ)
    (hz : Spark Z) : ∃ v : Coords m, T.valid Z v := by
  cases T with
  | ordinary h =>
    refine ⟨axis (A i),fun j => by simp [axis,A.injective.eq_iff],?_⟩
    intro y F _ _
    have eq : vecMul (axis (A i)) (labels y D) = y (D (A i)) := by
      rw [expand_rows]
      exact sum_axis_eval (labels y D) (A i)
    rw [eq]
    exact ⟨.ordinary _ h,fun _ hh => hh.elim⟩
  | charge H =>
    obtain ⟨u,hu,he⟩ := H.pivot.realize _ hz
    refine ⟨H.pivot.output u,he,?_⟩
    intro y F hf heq
    refine ⟨H.actual y F hf u (heq.symm ▸ hu),?_⟩
    intro h hh
    change H.h = h at hh
    subst h
    exact H.ready _ _ hf (heq.symm ▸ hz)
end Ticket

variable {ι : Type*} [Fintype ι] {p n' : ι → ℕ}

/-- Solver for one entire donor over one receiver. All of its slots
share Y and the successor's quotient. The constructor is valid for
arbitrary patterns of coincidences between *different* slots. -/
theorem donor_step
    (R : Receiver L b c g) (D : Fin m ↪ Fin r) (U : Fin s ↪ Fin r)
    (A : ∀ j : ι, Fin (n' j) ↪ Fin m)
    (T : ∀ j i, Ticket R D U (A j) i)
    {k : ℕ} (Q : Matrix (Fin b) (Fin k) ℂ) (Y₀ : Matrix (Fin s) (Fin b) ℂ)
    (hY : Function.Surjective Y₀.mulVec) (far : farRank (Y₀ * Q)) (width : k ≤ s)
    (B : ∀ j, Matrix (Fin (p j)) (Fin k) ℂ)
    (hb : ∀ j, Function.Surjective (B j).mulVec)
    (cap : ∀ j, p j + n' j ≤ k) (mb : m ≤ b) :
    ∃ (Y : Matrix (Fin m) (Fin b) ℂ) (H : ∀ j, Matrix (Fin (n' j)) (Fin b) ℂ),
      Function.Surjective Y.mulVec ∧ farRank (Y * Q) ∧
      (∀ j, Function.Surjective (stackRows (B j) (H j * Q)).mulVec) ∧
      (∀ y : ListOf r b, labels y U = Y₀ → labels y D = Y →
        ∀ j i, R.Origin y (H j i) (T j i).tag ∧
          ∀ h, (T j i).uses h → ReadyAt R h y) := by
  classical
  let C (Z : Matrix (Fin m) (Fin (b-s)) ℂ) (j : ι) : Matrix (Fin (n' j)) (Fin m) ℂ :=
    Matrix.of (fun i => if hz : Spark Z then ((T j i).exists_valid _ hz).choose else 0)
  have hs (Z : Matrix (Fin m) (Fin (b-s)) ℂ) (hz : Spark Z) (j : ι) (i : Fin (n' j)) :
      (T j i).valid Z (C Z j i) := by
    simp only [C,dif_pos hz]
    exact ((T j i).exists_valid _ hz).choose_spec
  have hc (Z : Matrix (Fin m) (Fin (b-s)) ℂ) (hz : Spark Z) (j : ι) :
      Function.Surjective (C Z j).mulVec := anchor_onto _ (A j) (fun i => (hs _ hz j i).1)
  obtain ⟨F,Y,hf,hz,raw,hy,slots⟩ := active_step B C hb hc cap mb Y₀ Q hY far width
  refine ⟨Y,fun j => C (Y * F) j * Y,raw,hy,fun j => ?_,?_⟩
  · rw [Matrix.mul_assoc]
    exact slots j
  intro y hu hd j i
  have h := (hs _ hz j i).2 y F (hu.symm ▸ hf) (by rw [hd])
  rw [hd] at h
  exact h

#print axioms Ticket.exists_valid
#print axioms donor_step
end
end RectangularH3.Centered
