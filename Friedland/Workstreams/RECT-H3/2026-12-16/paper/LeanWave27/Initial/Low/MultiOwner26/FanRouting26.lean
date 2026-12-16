import FanAddress26
import TailActualData

namespace RectangularH3.OneSided.Many.Fan.Uniform
noncomputable section
set_option linter.unusedSectionVars false
open TailPlus (Wide Tail)
open TailFlex (fresh fresh_group fresh_no_recv fresh_no_donor)
variable {m d s u n : ℕ} [NeZero m]

def embed (s u : ℕ) (h : m≤2*n) (k : Bucket m) : (Fin m × Fin n) ↪ W m n s u :=
  ⟨fun r => .inl (donor h k r),fun _ _ e => donor_injective h k (Sum.inl.inj e)⟩

def ordinary (C : Plan m d s u) (h : m≤2*n) (q : Q s u) :
    TailActual.Route (ord C q) (g (n:=n) C) (tag C) where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  core := embed s u h _
  coreColors := donor_group h _
  coreReceivers := fun r i e => donor_ne h _ r i (Sum.inl.inj e)
  donorSafe := fun _ => by simp [embed]
  send := ⟨fun t => .inr (permute q t),fun _ _ e => (permute q).injective (Sum.inr.inj e)⟩
  color := ⟨tint C ∘ permute q,(tint_inj C).comp (permute q).injective⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun t e => permute_safe q t (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embed]

def dependent (C : Plan m d s u) (h : m≤2*n) (w : 2*m≤n) (j : Fin d) :
    Route (.inr (pureSlot C j)) (g (n:=n) C) (tag C) where
  owner := fun x => .inl (fresh w (ownerColor C j x))
  diff := by
    intro x y e
    change group (fresh w (ownerColor C j x))=group (fresh w (ownerColor C j y)) at e
    rw [fresh_group,fresh_group] at e
    exact owner_inj C j e
  extraPair := by
    intro x
    change dep C (group (fresh w (ownerColor C j x)))=.inr (pureSlot C j)
    rw [fresh_group,mark_owner]
  recvSafe := fun i x e => fresh_no_recv w _ _ i (Sum.inl.inj e.symm)
  core := embed s u h _
  coreColors := donor_group h _
  coreReceivers := fun r i e => donor_ne h _ r i (Sum.inl.inj e)
  donorSafe := fun r x e => fresh_no_donor w h _ _ r (Sum.inl.inj e.symm)
  send := ⟨fun t => .inr ((addr C).symm (sendIdx C j t)),fun _ _ e =>
    send_inj C j ((addr C).symm.injective (Sum.inr.inj e))⟩
  color := ⟨tint C ∘ (addr C).symm ∘ sendIdx C j,
    (tint_inj C).comp ((addr C).symm.injective.comp (send_inj C j))⟩
  colors := fun _ => rfl
  extraMarked := mark_send C j
  ownerSafe := fun _ _ => by simp
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embed]

open Classical in
def routes (C : Plan m d s u) (h : m≤2*n) (w : 2*m≤n) : ∀ k,
    TailActual.Route k (g (n:=n) C) (tag C) ⊕ Route k (g (n:=n) C) (tag C)
  | .inl i => by
      let e := get_ord C i
      exact e.choose_spec ▸ Sum.inl (ordinary C h e.choose)
  | .inr j => by
      by_cases e : j.val<d
      · exact .inr (dependent C h w ⟨j.val,e⟩)
      · let eq := get_dep C j (by omega)
        exact eq.choose_spec ▸ Sum.inl (ordinary C h eq.choose)

#print axioms ordinary
#print axioms dependent
#print axioms routes
end
end RectangularH3.OneSided.Many.Fan.Uniform
