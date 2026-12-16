import ArcRow27

namespace RectangularH3.OneSided.Many.Fan.Uniform.Arc
noncomputable section
set_option linter.unusedSectionVars false
variable {m d s u n : ℕ} [NeZero m]

theorem joint_owner (C : Plan m d s u) :
    Function.Injective (fun p : Fin d × Option (B s) => ownerColor C p.1 p.2) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  change ownerColor C i x = ownerColor C j y at he
  have hs := congrArg (dep C) he
  rw [mark_owner,mark_owner] at hs
  have hij : i=j := Fin.ext (congrArg (fun z : Fin m => z.val) (Sum.inr.inj hs))
  subst j
  exact Prod.ext rfl (owner_inj C i he)

theorem mkpaint (C : Plan m d s u) (n : ℕ) :
    ∃ π : Equiv.Perm (Fin m), ∀ i x, π (ownerColor C i x)=paint C n i (colIndex C x) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ (fun p : Fin d × Option (B s) =>
    paint C n p.1 (colIndex C p.2)) (joint_owner C) (by
      rintro ⟨i,x⟩ ⟨j,y⟩ e
      have hin : (i,colIndex C x)=(j,colIndex C y) := paint_inj C n e
      exact Prod.ext (Prod.mk.inj hin).1 ((colIndex C).injective (Prod.mk.inj hin).2))
  exact ⟨σ, fun i x => hσ (i,x)⟩

theorem mkslot (C : Plan m d s u) (n : ℕ) :
    ∃ π : Equiv.Perm (Fin m), ∀ i, π (pureSlot C i)=anchor C n i :=
  Equiv.Perm.exists_extending_pair (pureSlot C) (anchor C n)
    (fun _ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h)) (anchor_inj C n)

def relabel (π : Equiv.Perm (Fin m)) : Equiv.Perm (Bucket m) :=
  Equiv.sumCongr (Equiv.refl _) π

def tone (C : Plan m d s u) (π : Equiv.Perm (Fin m)) : W m n s u → Fin m :=
  Sum.elim group (π ∘ tint C)

def stamp (C : Plan m d s u) (π ρ : Equiv.Perm (Fin m)) :
    Labels (W m n s u) m → Bucket m :=
  Sum.elim (Sum.elim Prod.fst (relabel ρ ∘ ord C)) (relabel ρ ∘ dep C ∘ π.symm)

def ordinary (C : Plan m d s u) (h : m≤2*n) (π ρ : Equiv.Perm (Fin m)) (q : Q s u) :
    TailActual.Route (relabel ρ (ord C q)) (tone (n:=n) C π) (stamp C π ρ) where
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
  color := ⟨π ∘ tint C ∘ permute q,
    π.injective.comp ((tint_inj C).comp (permute q).injective)⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun t e => permute_safe q t (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embed]

def dependent (C : Plan m d s u) (h : m≤2*n) (π ρ : Equiv.Perm (Fin m))
    (hπ : ∀ i x, π (ownerColor C i x)=paint C n i (colIndex C x))
    (hρ : ∀ i, ρ (pureSlot C i)=anchor C n i) (j : Fin d) :
    Route (.inr (anchor C n j)) (tone (n:=n) C π) (stamp C π ρ) where
  owner := fun x => .inl (row C h j (colIndex C x))
  diff := by
    intro x y e
    change group (row C h j (colIndex C x))=group (row C h j (colIndex C y)) at e
    rw [row_color,row_color,←hπ,←hπ] at e
    exact owner_inj C j (π.injective e)
  extraPair := by
    intro x
    change relabel ρ (dep C (π.symm (group (row C h j (colIndex C x))))) = .inr (anchor C n j)
    rw [row_color,←hπ,Equiv.symm_apply_apply,mark_owner]
    exact congrArg Sum.inr (hρ j)
  recvSafe := fun _ _ => by simp [row]
  core := embed s u h _
  coreColors := donor_group h _
  coreReceivers := fun r i e => donor_ne h _ r i (Sum.inl.inj e)
  donorSafe := fun r x e => row_safe C h j _ r (Sum.inl.inj e.symm)
  send := ⟨fun t => .inr ((addr C).symm (sendIdx C j t)),fun _ _ e =>
    send_inj C j ((addr C).symm.injective (Sum.inr.inj e))⟩
  color := ⟨π ∘ tint C ∘ (addr C).symm ∘ sendIdx C j,π.injective.comp
    ((tint_inj C).comp ((addr C).symm.injective.comp (send_inj C j)))⟩
  colors := fun _ => rfl
  extraMarked := by
    intro t
    change relabel ρ (dep C (π.symm (π (tint C ((addr C).symm (sendIdx C j t)))))) =
      .inr (anchor C n j)
    rw [Equiv.symm_apply_apply,mark_send]
    exact congrArg Sum.inr (hρ j)
  ownerSafe := fun _ _ => by simp
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embed]

#print axioms mkpaint
#print axioms mkslot
#print axioms ordinary
#print axioms dependent
end
end RectangularH3.OneSided.Many.Fan.Uniform.Arc
