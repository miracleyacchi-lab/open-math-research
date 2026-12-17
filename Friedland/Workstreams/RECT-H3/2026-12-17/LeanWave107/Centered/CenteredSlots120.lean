import CenteredLocal119

/-! A slot certificate has no choices of z and no ambient rank assumption.
It may be local to a single receiver. Literal labels are not duplicated
merely because they have several derivative contributions. -/
namespace RectangularH3.Centered
open Packet Matrix MvPolynomial
noncomputable section
variable {a b c r m n : ℕ} {L : Motion a r} {g : Fin a}

theorem all_axes (S : Submodule ℂ (Ambient a b c)) (w : Coords c)
    (h : ∀ j, box (axis g) (axis j) w ∈ S) (u : Coords b) :
    box (axis g) u w ∈ S := by
  have he : (∑ j, u j • axis j) = u := by funext p; simp [Finset.sum_apply,axis]
  change middleBox (axis g) w u ∈ S
  rw [←he,map_sum]
  simp_rw [map_smul]
  exact S.sum_mem fun i _ => S.smul_mem _ (h i)

theorem complete_middle (S : Submodule ℂ (Ambient a b c)) (w : Coords c)
    (U : Matrix (Fin m) (Fin b) ℂ) (F : Matrix (Fin b) (Fin (b-m)) ℂ)
    (hF : QuotientSplit U F) (ho : ∀ i, box (axis g) (U i) w ∈ S)
    (Y : Matrix (Fin n) (Fin b) ℂ) (hy : ∀ i, box (axis g) (Y i) w ∈ S)
    (hf : Function.Surjective (fun u => vecMul u (Y * F))) (v : Coords b) :
    box (axis g) v w ∈ S := by
  obtain ⟨u,hu⟩ := hf (vecMul v F)
  dsimp only at hu
  have hk : vecMul (v - vecMul u Y) F = 0 := by
    rw [sub_vecMul,vecMul_vecMul,hu,sub_self]
  obtain ⟨l,hl⟩ := (hF.exact _).mp hk
  have key : v = vecMul l U + vecMul u Y := by rw [hl,sub_add_cancel]
  change middleBox (axis g) w v ∈ S
  rw [key,map_add,expand_rows,expand_rows,map_sum,map_sum]
  simp_rw [map_smul]
  exact S.add_mem (S.sum_mem fun i _ => S.smul_mem _ (ho i))
    (S.sum_mem fun i _ => S.smul_mem _ (hy i))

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

include s in
theorem local_seed :
    ∃ v : Raw r b c → ℂ, Function.Surjective (R.D.map (eval v)).mulVec ∧
      covers (R.B.map (eval v)) (R.D.map (eval v)) := by
  classical
  have ht := s.ct
  let e : Fin s.t ⊕ Fin (c-s.t) ≃ Fin c := Fintype.equivFinOfCardEq (by simp; omega)
  obtain ⟨z,head,slot⟩ := s.third e
  let S := R.image s.y z
  have own (i : Fin s.m) (k : Fin c) :
      box (axis g) (labels s.y s.own i) (axis k) ∈ S := R.key_mem s.y z _ (s.left i k)
  have complete (k : Fin c) (u : Coords b) : box (axis g) u (axis k) ∈ S := by
    obtain ⟨i,rfl⟩ := e.surjective k
    cases i with
    | inl i =>
      rcases s.right i with h | ⟨n,don,keys,fill⟩
      · rw [←head i]
        exact all_axes S _ (fun j => R.key_mem s.y z _ (h j)) u
      refine complete_middle S _ _ _ s.hf (fun i' => own i' _) (labels s.y don) ?_ fill u
      intro j
      rw [←head i]
      exact R.key_mem s.y z _ (keys j)
    | inr i =>
      refine complete_middle S _ _ _ s.hf (fun i' => own i' _) (s.Y i) ?_ (s.fill i) u
      intro j
      have hh := R.of_origin s.y z (s.provenance i j)
      rw [slot (i,j)] at hh
      exact hh
  refine ⟨pack s.y z,R.onto _ _ s.ready,R.covers_of_boxes _ _ ?_⟩
  intro u w
  have he : (∑ j, w j • axis j) = w := by funext p; simp [Finset.sum_apply,axis]
  change thirdBox (axis g) u w ∈ S
  rw [←he,map_sum]
  simp_rw [map_smul]
  exact S.sum_mem fun j _ => S.smul_mem _ (complete j u)

end SlotSeed

theorem grid_of_local_slots (L : Motion a r) (R : ∀ g, Receiver L b c g)
    (s : ∀ g, SlotSeed (R g)) : GridSpan a b c r :=
  grid_of_local_charges L R (fun g => (s g).local_seed)

#print axioms SlotSeed.local_seed
#print axioms grid_of_local_slots
end
end RectangularH3.Centered
