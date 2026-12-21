import G29OneTargetAllocationFacts

namespace RectangularH3.G29OneTarget

/-- Stage 0 is the physical previous owner. Stage 23 is the physical
next owner. The fixed receiver is never overwritten. -/
def reverseOwner (g : Fin 25) (i : Fin 24) : Fin 25 :=
  ⟨(g.val+24-i.val)%25, Nat.mod_lt _ (by decide)⟩

theorem reverse_starts_prev (g : Fin 25) :
    (reverseOwner g 0).val = prev g.val := by
  rfl

theorem reverse_next (g : Fin 25) (i : Fin 23) :
    next (reverseOwner g i.succ).val = (reverseOwner g i.castSucc).val := by
  unfold reverseOwner next
  change ((g.val+24-(i.val+1))%25+1)%25 = (g.val+24-i.val)%25
  omega

theorem reverse_outside (g : Fin 25) (i : Fin 24) : reverseOwner g i ≠ g := by
  intro h
  have hh := congrArg Fin.val h
  change (g.val+24-i.val)%25 = g.val at hh
  omega

theorem reverse_owner_injective (g : Fin 25) : Function.Injective (reverseOwner g) := by
  intro i j h
  have hh := congrArg Fin.val h
  change (g.val+24-i.val)%25 = (g.val+24-j.val)%25 at hh
  apply Fin.ext
  omega

/-- Takes each next step with the literal preceding donor state; adjacent
proofs do not choose an independent copy of a previously frozen donor. -/
theorem reverse_owner_chain {g : Fin 25} {S : Fin 25 → Type u}
    (Occ : Fin 24 → Type v)
    (Good : (i : Fin 24) → S (reverseOwner g i) → Occ i → Prop)
    (consumes : (i : Fin 23) → S (reverseOwner g i.castSucc) → Occ i.castSucc →
        S (reverseOwner g i.succ) → Occ i.succ → Prop)
    (base : ∃ y a, Good 0 y a)
    (step : ∀ (i : Fin 23) y a, Good i.castSucc y a →
      ∃ y' a', Good i.succ y' a' ∧ consumes i y a y' a') :
    ∃ (Y : ∀ i, S (reverseOwner g i)) (V : ∀ i, Occ i),
      (∀ i, Good i (Y i) (V i)) ∧
      ∀ i, consumes i (Y i.castSucc) (V i.castSucc) (Y i.succ) (V i.succ) := by
  classical
  let T := fun i => {p : S (reverseOwner g i) × Occ i // Good i p.1 p.2}
  obtain ⟨y,a,hbase⟩ := base
  have hs (i : Fin 23) (x : T i.castSucc) :
      ∃ z : T i.succ, consumes i x.1.1 x.1.2 z.1.1 z.1.2 := by
    obtain ⟨u,v,huv,hk⟩ := step i x.1.1 x.1.2 x.2
    exact ⟨⟨(u,v),huv⟩,hk⟩
  let t : ∀ i, T i := Fin.induction ⟨(y,a),hbase⟩ (fun i x => Classical.choose (hs i x))
  refine ⟨fun i => (t i).1.1, fun i => (t i).1.2, fun i => (t i).2, fun i => ?_⟩
  simpa only [t, Fin.induction_succ] using Classical.choose_spec (hs i (t i.castSucc))

#print axioms reverse_next
#print axioms reverse_owner_chain
end RectangularH3.G29OneTarget
