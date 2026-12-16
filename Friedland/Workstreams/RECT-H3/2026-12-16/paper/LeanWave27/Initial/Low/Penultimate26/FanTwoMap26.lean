import FanRouting26
import ManyReserve

/-! A single old reserve suffices when there is at most one new
singleton.  Additional pairs are assigned to distinct tail labels. -/
namespace RectangularH3.OneSided.Many.Fan.Uniform.Single
noncomputable section
set_option linter.unusedSectionVars false
variable {m d s u n : ℕ} [NeZero m]

def grp (C : Plan m d s u) : W m n s u → Fin m :=
  Sum.elim group (Offset.prev m ∘ tint C)

def marks (C : Plan m d s u) : Labels (W m n s u) m → Bucket m :=
  Sum.elim (Sum.elim Prod.fst (ord C)) (dep C ∘ (Offset.prev m).symm)

def point (C : Plan m d s u) (h : m≤2*n) (hw : d*s≤2*s+u)
    (j : Fin d) (x : Option (B s)) : W m n s u :=
  if (colIndex C x).val=0 then .inl (Offset.reserve h (pureSlot C j))
  else .inr ((addr C).symm ⟨d*(colIndex C x).val+j.val,
    (coord_bound (colIndex C x).isLt j.isLt).trans_le hw⟩)

theorem point_color (C : Plan m d s u) (h : m≤2*n) (hw : d*s≤2*s+u)
    (j : Fin d) (x : Option (B s)) :
    grp C (point C h hw j x) = Offset.prev m (ownerColor C j x) := by
  unfold point
  split
  · rename_i e
    change group (Offset.reserve h (pureSlot C j)) = _
    rw [Offset.reserve_group]
    apply congrArg (Offset.prev m)
    apply Fin.ext
    change j.val=d*(colIndex C x).val+j.val
    rw [e,mul_zero,zero_add]
  · simp only [grp,Sum.elim_inr,Function.comp_apply]
    apply congrArg (Offset.prev m)
    apply Fin.ext
    simp only [tint,Equiv.apply_symm_apply,ownerColor]

theorem point_recv (C : Plan m d s u) (h : m≤2*n) (hw : d*s≤2*s+u)
    (j : Fin d) (x : Option (B s)) (i : Fin n) :
    (Sum.inl (.inr (pureSlot C j),i):W m n s u) ≠ point C h hw j x := by
  unfold point
  split
  · exact fun e => Offset.reserve_no_recv h _ _ (Sum.inl.inj e.symm)
  · simp

theorem point_donor (C : Plan m d s u) (h : m≤2*n) (hw : d*s≤2*s+u)
    (j : Fin d) (x : Option (B s)) (r : Fin m × Fin n) :
    embed s u h (.inr (pureSlot C j)) r ≠ point C h hw j x := by
  unfold point
  split
  · exact fun e => Offset.reserve_no_donor h _ _ (Sum.inl.inj e.symm)
  · simp [embed]

theorem point_sender (C : Plan m d s u) (h : m≤2*n) (hw : d*s≤2*s+u)
    (hu : u≤1) (j : Fin d) (x : Option (B s)) (t : Fin u) :
    Sum.inr ((addr C).symm (sendIdx C j t)) ≠ point C h hw j x := by
  intro e
  unfold point at e
  split at e
  · simp at e
  · rename_i hx
    have eq := congrArg Fin.val ((addr C).symm.injective (Sum.inr.inj e))
    change d*t.val+j.val=d*(colIndex C x).val+j.val at eq
    have hp := C.pure
    have he := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (Nat.add_right_cancel eq)
    omega

#print axioms point_color
#print axioms point_sender
end
end RectangularH3.OneSided.Many.Fan.Uniform.Single

namespace RectangularH3.OneSided.Many.Fan.Uniform.Single
noncomputable section
set_option linter.unusedSectionVars false
variable {m d s u n : ℕ} [NeZero m]

def ordinary (C : Plan m d s u) (h : m≤2*n) (q : Q s u) :
    TailActual.Route (ord C q) (grp (n:=n) C) (marks C) where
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
  color := ⟨Offset.prev m ∘ tint C ∘ permute q,
    (Offset.prev m).injective.comp ((tint_inj C).comp (permute q).injective)⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun t e => permute_safe q t (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embed]

def dependent (C : Plan m d s u) (h : m≤2*n) (hw : d*s≤2*s+u)
    (hu : u≤1) (j : Fin d) :
    Route (.inr (pureSlot C j)) (grp (n:=n) C) (marks C) where
  owner := point C h hw j
  diff := by
    intro x y e
    change grp C (point C h hw j x)=grp C (point C h hw j y) at e
    rw [point_color,point_color] at e
    exact owner_inj C j ((Offset.prev m).injective e)
  extraPair := by
    intro x
    change dep C ((Offset.prev m).symm (grp C (point C h hw j x)))=.inr (pureSlot C j)
    rw [point_color,Equiv.symm_apply_apply,mark_owner]
  recvSafe := fun i x => point_recv C h hw j x i
  core := embed s u h _
  coreColors := donor_group h _
  coreReceivers := fun r i e => donor_ne h _ r i (Sum.inl.inj e)
  donorSafe := fun r x => point_donor C h hw j x r
  send := ⟨fun t => .inr ((addr C).symm (sendIdx C j t)),fun _ _ e =>
    send_inj C j ((addr C).symm.injective (Sum.inr.inj e))⟩
  color := ⟨Offset.prev m ∘ tint C ∘ (addr C).symm ∘ sendIdx C j,
    (Offset.prev m).injective.comp ((tint_inj C).comp
      ((addr C).symm.injective.comp (send_inj C j)))⟩
  colors := fun _ => rfl
  extraMarked := by
    intro t
    change dep C ((Offset.prev m).symm (Offset.prev m
      (tint C ((addr C).symm (sendIdx C j t)))))=.inr (pureSlot C j)
    rw [Equiv.symm_apply_apply,mark_send]
  ownerSafe := fun t x => point_sender C h hw hu j x t
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embed]

open Classical in
def routes (C : Plan m d s u) (h : m≤2*n) (hw : d*s≤2*s+u) (hu : u≤1) : ∀ k,
    TailActual.Route k (grp (n:=n) C) (marks C) ⊕ Route k (grp (n:=n) C) (marks C)
  | .inl i => by
      let e := get_ord C i
      rw [←e.choose_spec]
      exact Sum.inl (ordinary C h e.choose)
  | .inr j => by
      by_cases e : j.val<d
      · exact .inr (dependent C h hw hu ⟨j.val,e⟩)
      · let eq := get_dep C j (by omega)
        rw [←eq.choose_spec]
        exact Sum.inl (ordinary C h eq.choose)

#print axioms dependent
#print axioms routes
end
end RectangularH3.OneSided.Many.Fan.Uniform.Single
