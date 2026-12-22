import CenteredTicket123

/-! Induction on a purely combinatorial reverse schedule. The invariant
quantifies over *all* extensions of the processed rows, so a later step
cannot invalidate earlier local witnesses. -/
namespace RectangularH3.Centered
open Packet Matrix
noncomputable section
variable {a b c r e k m s : ℕ} {L : Motion a r} {g : Fin a} {R : Receiver L b c g}

structure Table (R : Receiver L b c g) (e : ℕ) where
  size : ℕ
  U : Fin size ↪ Fin r
  frozen : Fin r → Prop
  fixed : ∀ i, frozen (U i)
  p : Fin e → ℕ
  tag : ∀ j, Fin (p j) → Fin r
  paid : Fin R.p → Prop

structure Step (V : Table R e) (k : ℕ) where
  m : ℕ
  D : Fin m ↪ Fin r
  fresh : ∀ i, ¬ V.frozen (D i)
  n : Fin e → ℕ
  A : ∀ j, Fin (n j) ↪ Fin m
  T : ∀ j i, Ticket R D V.U (A j) i
  width : k ≤ V.size
  cap : ∀ j, V.p j + n j ≤ k
  mb : m ≤ b

def Step.next {V : Table R e} (X : Step V k) : Table R e where
  size := X.m
  U := X.D
  frozen := fun i => V.frozen i ∨ i ∈ Set.range X.D
  fixed := fun i => Or.inr (Set.mem_range_self i)
  p := fun j => V.p j + X.n j
  tag := fun j l => Sum.elim (V.tag j) (fun i => (X.T j i).tag) (finSumFinEquiv.symm l)
  paid := fun h => V.paid h ∨ ∃ j i, (X.T j i).uses h

inductive Reach (k : ℕ) (V : Table R e) : Table R e → Prop where
  | nil : Reach k V V
  | add {S : Table R e} (p : Reach k V S) (X : Step S k) : Reach k V X.next

structure Witness (V : Table R e) (Q : Matrix (Fin b) (Fin k) ℂ)
    (P : ListOf r b → Prop) where
  y : ListOf r b
  raw : Function.Surjective (labels y V.U).mulVec
  far : farRank (labels y V.U * Q)
  rows : ∀ j, Matrix (Fin (V.p j)) (Fin b) ℂ
  rank : ∀ j, Function.Surjective (rows j * Q).mulVec
  stable : ∀ z : ListOf r b, (∀ l, V.frozen l → z l = y l) →
    P z ∧ (∀ j i, R.Origin z (rows j i) (V.tag j i)) ∧
      (∀ h, V.paid h → ReadyAt R h z)

theorem write_block (y : ListOf r b) (D : Fin m ↪ Fin r) (Y : Matrix (Fin m) (Fin b) ℂ) :
    ∃ z : ListOf r b, labels z D = Y ∧ ∀ i, i ∉ Set.range D → z i = y i := by
  classical
  let z : ListOf r b := fun i => if h : ∃ j, D j = i then Y h.choose else y i
  refine ⟨z,?_,fun i hi => dif_neg hi⟩
  ext i l
  have h : ∃ j, D j = D i := ⟨i,rfl⟩
  simp only [labels,Matrix.of_apply,z,dif_pos h,D.injective h.choose_spec]

def join {p n : ℕ} (B : Matrix (Fin p) (Fin b) ℂ) (H : Matrix (Fin n) (Fin b) ℂ) :
    Matrix (Fin (p+n)) (Fin b) ℂ :=
  (stackRows B H).submatrix finSumFinEquiv.symm id

theorem join_rank {p n : ℕ} (B : Matrix (Fin p) (Fin b) ℂ) (H : Matrix (Fin n) (Fin b) ℂ)
    (Q : Matrix (Fin b) (Fin k) ℂ)
    (hr : Function.Surjective (stackRows (B*Q) (H*Q)).mulVec) :
    Function.Surjective (join B H * Q).mulVec := by
  intro t
  obtain ⟨u,hu⟩ := hr (t ∘ finSumFinEquiv)
  refine ⟨u,?_⟩
  funext j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  have hh := congrFun hu i
  simp only [mulVec_apply_eq_sum,Matrix.mul_apply,join,Matrix.submatrix_apply,id_eq,
    Equiv.symm_apply_apply]
  cases i <;> exact hh

namespace Witness
variable {V V' : Table R e} {Q : Matrix (Fin b) (Fin k) ℂ} {P : ListOf r b → Prop}

theorem add (w : Witness V Q P) (X : Step V k) : Nonempty (Witness X.next Q P) := by
  obtain ⟨Y,H,raw,far,rank,valid⟩ := donor_step R X.D V.U X.A X.T Q (labels w.y V.U)
    w.raw w.far X.width (fun j => w.rows j * Q) w.rank X.cap X.mb
  obtain ⟨z,hz,hkeep⟩ := write_block w.y X.D Y
  refine ⟨⟨z,?_,?_,fun j => join (w.rows j) (H j),
    fun j => join_rank _ _ Q (rank j),?_⟩⟩
  · change Function.Surjective (labels z X.D).mulVec
    rwa [hz]
  · change farRank (labels z X.D * Q)
    rwa [hz]
  intro y agree
  have old (l) (hl : V.frozen l) : y l = w.y l :=
    (agree l (.inl hl)).trans (hkeep l (fun ⟨i,hi⟩ => X.fresh i (hi.symm ▸ hl)))
  have hu : labels y V.U = labels w.y V.U := by
    ext i l
    exact congrFun (old _ (V.fixed i)) l
  have hd : labels y X.D = Y := by
    rw [←hz]
    ext i l
    exact congrFun (agree _ (.inr (Set.mem_range_self i))) l
  have hnew := valid y hu hd
  obtain ⟨hp,hr,hh⟩ := w.stable y old
  refine ⟨hp,?_,?_⟩
  · intro j l
    change R.Origin y (join (w.rows j) (H j) l)
      (Sum.elim (V.tag j) (fun i => (X.T j i).tag) (finSumFinEquiv.symm l))
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective l
    have eq : join (w.rows j) (H j) (finSumFinEquiv i) = stackRows (w.rows j) (H j) i := by
      funext l
      simp only [join,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq]
    rw [eq,Equiv.symm_apply_apply]
    cases i with
    | inl i => exact hr j i
    | inr i => exact (hnew j i).1
  · intro h hpaid
    rcases hpaid with prior | ⟨j,i,hi⟩
    · exact hh _ prior
    exact (hnew j i).2 _ hi

theorem extend (w : Witness V Q P) (path : Reach k V V') : Nonempty (Witness V' Q P) := by
  induction path with
  | nil => exact ⟨w⟩
  | add _ X ih =>
    obtain ⟨w'⟩ := ih
    exact w'.add X

#print axioms extend
end Witness
end
end RectangularH3.Centered
