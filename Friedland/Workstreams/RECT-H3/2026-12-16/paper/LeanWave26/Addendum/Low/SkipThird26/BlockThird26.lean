import BlockReserve26

namespace RectangularH3.OneSided.Many.TailActual.Skip
noncomputable section
open TailPlus (Wide Tail)
open TailFlex.Three (Q ord tag cross cross_ne)
variable {m n : ℕ} [NeZero m]

def ordRoute (hm : 2≤m) (h : m≤2*n) (q : Q) :
    Route (ord q) (g (n:=n) hm) tag where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  core := embed hm h _
  coreColors := source_shade hm h _
  coreReceivers := fun r i e => source_ne hm h _ r i (Sum.inl.inj e)
  donorSafe := fun _ => by simp [embed]
  send := ⟨fun _ => .inr (cross q),fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => tint m n (cross q),fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun _ e => cross_ne q (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun _ _ => by simp [embed]

def depRoute (hm : 2≤m) (h : m≤2*n) (w : m≤n+2) (j : Fin m) (hj : j≠0) :
    Route (.inr j) (g (n:=n) hm) tag where
  owner := owner h j
  extra := none
  extraKind := Or.inr rfl
  extraPair := by
    change Sum.inr ((Offset.prev m).symm (g hm (owner h j)))=Sum.inr j
    rw [owner_pal,Equiv.symm_apply_apply]
  recvSafe := fun _ => by simp [owner,atRow]
  core := embed hm h _
  coreColors := source_shade hm h _
  coreReceivers := fun r i e => source_ne hm h _ r i (Sum.inl.inj e)
  donorSafe := owner_safe hm h j
  send := ⟨fun _ => second w j hj,fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => Offset.prev m j,fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => second_pal hm w j hj
  extraMarked := fun _ => by
    change Sum.inr ((Offset.prev m).symm (Offset.prev m j)) = Sum.inr j
    rw [Equiv.symm_apply_apply]
  ownerSafe := fun _ => second_ne h w j hj
  sendRecv := fun _ => second_recv w j hj
  sendDonor := fun _ => second_safe hm h w j hj

def routes (hm : 2≤m) (h : m≤2*n) (w : m≤n+2) : ∀ k, Route k (g (n:=n) hm) tag
  | .inl i => ordRoute hm h (.inl i)
  | .inr j => by
    by_cases e : j=0
    · subst j; exact ordRoute hm h (.inr 0)
    · exact depRoute hm h w j e

theorem third_grid (hm : 2≤m) (h : m≤2*n) (w : m≤n+2) :
    let b := (m+2)*n+3
    GridSpan 4 b (b+m+2) (2*b+m) := by
  have hs := slices (by omega : 0<n) (g hm) tag (fun _ _ => rfl) (routes hm h w)
  simpa only [Fintype.card_fin,Nat.add_assoc,Nat.reduceAdd] using hs

theorem exact_third_grid (b m : ℕ) (hm : 2≤m) (hr : b%(m+2)=3)
    (h : m≤2*(b/(m+2))) (w : m≤b/(m+2)+2) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  let _ : NeZero m := ⟨by omega⟩
  have he := Nat.mod_add_div b (m+2)
  rw [hr] at he
  have hb : b=(m+2)*(b/(m+2))+3 := by omega
  have hpos : 0<b/(m+2) := by omega
  have hb' : 4≤b := by rw [hb]; nlinarith
  have hbudget := Nat.mul_le_mul_left (m+2) h
  have hcrit : m*(m+4)<2*b+m+4 := by
    have hw := Nat.mul_le_mul_left m w
    rw [hb]
    by_cases he : m=2
    · subst m;omega
    · nlinarith [Nat.mul_le_mul_left m (show 3≤m by omega)]
  rw [(long_rank_iff b m hb').mpr hcrit,hb]
  exact third_grid hm h w

#print axioms third_grid
#print axioms exact_third_grid
end
end RectangularH3.OneSided.Many.TailActual.Skip
