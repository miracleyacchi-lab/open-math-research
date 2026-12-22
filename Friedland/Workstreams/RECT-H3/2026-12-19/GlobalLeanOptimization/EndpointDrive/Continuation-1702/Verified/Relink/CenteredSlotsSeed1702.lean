import CenteredSlotsAxes1702

namespace RectangularH3.Centered
open Packet Matrix MvPolynomial
noncomputable section
variable {a b c r m n : ℕ} {L : Motion a r} {g : Fin a}

/-- Full-pivot heads either belong to this receiver, or are incoming
labels with actual projected middle span verified for that head. -/
structure SlotSeed (R : Receiver L b c g) where
  y : ListOf r b
  ready : R.ready y
  m : ℕ
  t : ℕ
  own : Fin m → Fin r
  head : Fin t ↪ Fin r
  ct : t ≤ c
  F : Matrix (Fin b) (Fin (b-m)) ℂ
  hf : QuotientSplit (labels y own) F
  left : ∀ i k, R.hasKey (.inl (own i),.inr k)
  right : ∀ i, (∀ j, R.hasKey (.inr j,.inl (head i))) ∨
    ∃ (n : ℕ) (don : Fin n → Fin r), (∀ j, R.hasKey (.inl (don j),.inl (head i))) ∧
      Function.Surjective (fun u => vecMul u (labels y don * F))
  tag : Fin (c-t) × Fin (b-m) → Fin r
  external : ∀ i j, head i ≠ tag j
  consistent : ∀ i j, tag i = tag j → i.1 = j.1
  Y : Fin (c-t) → Matrix (Fin (b-m)) (Fin b) ℂ
  provenance : ∀ i j, R.Origin y (Y i j) (tag (i,j))
  fill : ∀ i, Function.Surjective (fun u => vecMul u (Y i * F))

namespace SlotSeed
variable {R : Receiver L b c g} (s : SlotSeed R)

theorem third (e : Fin s.t ⊕ Fin (c-s.t) ≃ Fin c) :
    ∃ z : ListOf r c, (∀ i, z (s.head i) = axis (e (.inl i))) ∧
      (∀ q, z (s.tag q) = axis (e (.inr q.1))) := by
  classical
  let z : ListOf r c := fun j =>
    if u : ∃ i, s.head i = j then axis (e (.inl u.choose))
    else if v : ∃ q, s.tag q = j then axis (e (.inr v.choose.1)) else 0
  refine ⟨z,?_,?_⟩
  · intro i
    have h : ∃ u, s.head u = s.head i := ⟨i,rfl⟩
    simp only [z,dif_pos h,s.head.injective h.choose_spec]
  · intro q
    have h : ¬ ∃ i, s.head i = s.tag q := fun ⟨i,hi⟩ => s.external i q hi
    have hq : ∃ p, s.tag p = s.tag q := ⟨q,rfl⟩
    simp only [z,dif_neg h,dif_pos hq,s.consistent hq.choose q hq.choose_spec]


end SlotSeed
end
end RectangularH3.Centered
