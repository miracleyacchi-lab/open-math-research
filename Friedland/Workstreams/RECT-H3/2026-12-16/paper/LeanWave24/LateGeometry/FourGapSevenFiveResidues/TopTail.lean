import TailPlusGrid

/-! An unbounded family beyond the four-row fourth gap. For an arbitrary
number m of colours, a tail of size m+1 uses all m colours. There is one
purely dependent receiver slot, with the sole long local block; every
other slot has one ordinary tail label. -/
namespace RectangularH3.OneSided.Many.TailPlus.Top
noncomputable section
set_option linter.unusedSectionVars false

abbrev Q (m : ℕ) := Tail (Fin (m-1))

def endColour {m : ℕ} [NeZero m] : Fin m := ⟨m-1,by have := NeZero.pos m;omega⟩

variable {m n : ℕ} [NeZero m]

def idx (d : Fin m) : Q m :=
  if h : d.val<2 then .inl ⟨d.val,h⟩
  else .inr ⟨d.val-2,by have hd := d.isLt;omega⟩

def step (i : Fin (m-1)) : Fin m :=
  ⟨i.val+1,by have hi := i.isLt;omega⟩

def low (i : Fin (m-1)) : Fin m :=
  ⟨i.val,by have hi := i.isLt;omega⟩

variable (hm : 2≤m)

def colour : Q m → Fin m
  | .inl i => ⟨i.val,by have hi := i.isLt;omega⟩
  | .inr i => ⟨(i.val+2)%m, Nat.mod_lt _ (NeZero.pos m)⟩

theorem colour_idx (d : Fin m) : colour hm (idx d) = d := by
  apply Fin.ext
  unfold idx
  split
  · rfl
  · rename_i h
    change (d.val-2+2)%m = d.val
    rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt d.isLt]

def send (p : Q m) (i : Fin (m-1)) : Q m := idx (colour hm p + step i)

theorem send_injective (p : Q m) : Function.Injective (colour hm ∘ send hm p) := by
  intro i j he
  simp only [Function.comp_apply,send,colour_idx] at he
  have hv := congrArg Fin.val (add_left_cancel he)
  change i.val+1=j.val+1 at hv
  exact Fin.ext (by omega)

theorem send_not_owner (p : Q m) (i : Fin (m-1)) : send hm p i ≠ p := by
  intro he
  have hc := congrArg (colour hm) he
  simp only [send,colour_idx] at hc
  have h' : step i=0 := add_left_cancel (a := colour hm p) (by simpa using hc)
  have hv := congrArg Fin.val h'
  change i.val+1=0 at hv
  omega

def grp : Wide m n (Fin (m-1)) → Fin m :=
  Sum.elim group (colour hm)

def ordinary : Q m → Bucket m := Sum.elim Sum.inl (Sum.inr ∘ low)
def mark : Labels (Wide m n (Fin (m-1))) m → Bucket m :=
  Sum.elim (Sum.elim Prod.fst ordinary) (fun _ => .inr (endColour (m:=m)))

def ordRoute (h : m≤2*n) (p : Q m) :
    Route h (ordinary p) (grp (n:=n) hm) mark where
  owner := .inr p
  extra := some (.inr p)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  donorSafe := fun _ => by simp
  send := ⟨send hm p,fun _ _ e => send_injective hm p (congrArg (colour hm) e)⟩
  color := ⟨colour hm ∘ send hm p,send_injective hm p⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun i e => send_not_owner hm p i (Sum.inr.inj e)

def depRoute (h : m≤2*n) :
    Route h (.inr (endColour (m:=m))) (grp (n:=n) hm) mark where
  owner := .inl (Offset.reserve h (endColour (m:=m)))
  extra := none
  extraKind := Or.inr rfl
  extraPair := rfl
  recvSafe := fun i e => Offset.reserve_no_recv h (endColour (m:=m)) i (Sum.inl.inj e.symm)
  donorSafe := fun r e => Offset.reserve_no_donor h (endColour (m:=m)) r (Sum.inl.inj e.symm)
  send := ⟨idx ∘ low,fun i j e => Fin.ext (congrArg (fun d : Fin m => d.val)
    (show low i=low j from by
      have hv := congrArg (colour hm) e
      simp only [Function.comp_apply,colour_idx] at hv
      exact hv))⟩
  color := ⟨low,fun _ _ e => Fin.ext (congrArg (fun d : Fin m => d.val) e)⟩
  colors := fun i => colour_idx hm (low i)
  extraMarked := fun _ => rfl
  ownerSafe := fun _ => by simp

def routes (h : m≤2*n) : ∀ k : Bucket m, Route h k (grp (n:=n) hm) mark
  | .inl i => ordRoute hm h (.inl i)
  | .inr j => by
    by_cases e : j=endColour (m:=m)
    · subst j
      exact depRoute hm h
    · have hj : j.val<m-1 := by
        by_contra! hn
        have hj := j.isLt
        apply e
        apply Fin.ext
        change j.val=m-1
        omega
      exact ordRoute hm h (.inr ⟨j.val,hj⟩)

include hm in
theorem top_slices (hn : 0<n) (h : m≤2*n) :
    let b := (m+2)*n+m+1
    GridSpan 4 b (b+m+2) (2*b+m) := by
  have hs := slices hn h (grp hm) mark (fun _ => rfl) (fun _ _ => rfl) (routes hm h)
  have he : (m+2)*n + 2 + (m-1) = (m+2)*n+m+1 := by omega
  simpa only [Fintype.card_fin,he] using hs

include hm in
theorem top_expected (hn : 0<n) (h : m≤2*n)
    (hcrit : m*(m+4) < 2*((m+2)*n+m+1)+m+4) :
    let b := (m+2)*n+m+1
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  intro b
  have hm0 : 4≤b := by dsimp [b]; nlinarith
  rw [(long_rank_iff b m hm0).mpr hcrit]
  exact top_slices hm hn h

theorem top_room_even {m n : ℕ} (hm : 2≤m) (he : Even m)
    (hcrit : m*(m+4) < 2*((m+2)*n+m+1)+m+4) : m≤2*n := by
  by_contra! h
  obtain ⟨k,hk⟩ := he
  have hnext : 2*n+2≤m := by omega
  have hx := Nat.mul_le_mul_right (m+2) hnext
  nlinarith

theorem top_residue (b m : ℕ) (hm : 2≤m)
    (hr : b%(m+2)=m+1) (hroom : Even m ∨ m≤2*(b/(m+2)))
    (hcrit : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  let n := b/(m+2)
  have hdiv := Nat.mod_add_div b (m+2)
  rw [hr] at hdiv
  have he : b=(m+2)*n+m+1 := by dsimp [n]; omega
  have hc : m*(m+4) < 2*((m+2)*n+m+1)+m+4 := by rw [←he]; exact hcrit
  have h : m≤2*n := hroom.elim (fun hv => top_room_even hm hv hc) id
  have hn : 0<n := by omega
  let _ : NeZero m := ⟨by omega⟩
  rw [he]
  exact top_expected hm hn h hc

/-- In the critical-rank range the only problematic width quotient
has m equal to twice that quotient plus one. -/
theorem top_room_or {m n : ℕ}
    (hcrit : m*(m+4) < 2*((m+2)*n+m+1)+m+4) :
    m≤2*n ∨ m=2*n+1 := by
  by_cases h : m≤2*n
  · exact Or.inl h
  apply Or.inr
  by_contra! hne
  have hnext : 2*n+2≤m := by omega
  have hx := Nat.mul_le_mul_right (m+2) hnext
  nlinarith

#print axioms top_slices
#print axioms top_expected
#print axioms top_residue
#print axioms top_room_or
end
end RectangularH3.OneSided.Many.TailPlus.Top
