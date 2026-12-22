import CenteredSlotsSeed1702

namespace RectangularH3.Centered
open Packet Matrix MvPolynomial
noncomputable section
variable {a b c r m n : ℕ} {L : Motion a r} {g : Fin a}

namespace SlotSeed
variable {R : Receiver L b c g} (s : SlotSeed R)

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


end
end RectangularH3.Centered
