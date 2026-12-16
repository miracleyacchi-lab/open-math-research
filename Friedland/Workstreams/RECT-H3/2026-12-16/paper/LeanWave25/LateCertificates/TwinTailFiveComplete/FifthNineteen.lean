import FifthFiveGrid

namespace RectangularH3.OneSided.Many.Fifth.Five.Nineteen
open TailPlus (Wide Tail)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

abbrev K := Bucket 5
abbrev R := Fin 5 × Fin 2

def paint : P 2 → Fin 5
  | .inl (.inl u,i) => ⟨2*u.val+i.val,by omega⟩
  | .inl (.inr j,i) => ⟨(j.val+i.val)%5,by omega⟩
  | .inr q => tint q

def replacement (d : Fin 5) : P 2 :=
  if h : d.val<4 then .inl (.inl ⟨d.val/2,by omega⟩,⟨d.val%2,by omega⟩)
  else .inr (label 4)

def core (k : K) (r : R) : P 2 :=
  let j : Fin 5 := ⟨(r.1.val+5-r.2.val)%5,by omega⟩
  if k=.inr j then replacement r.1 else .inl (.inr j,r.2)

theorem cinj : ∀ k : K, ∀ u v : R, core k u=core k v → u=v := by decide +kernel
theorem ccol : ∀ k : K, ∀ r : R, paint (core k r)=r.1 := by decide +kernel
theorem cavoid : ∀ k : K, ∀ r : R, ∀ i : Fin 2, core k r≠.inl (k,i) := by decide +kernel

def emb (k : K) : R ↪ P 2 := ⟨core k,fun u v => cinj k u v⟩

def xsend (p : Q) (t : T) : Fin 5 :=
  if index t=tint p then 3 else index t

theorem xinj : ∀ p : Q, ∀ t s : T, xsend p t=xsend p s → t=s := by decide +kernel
theorem xowner : ∀ p : Q, ∀ t : T, label (xsend p t)≠p := by decide +kernel
theorem xold : ∀ p : Q, ∀ r : R, core (order p) r≠.inr p := by decide +kernel
theorem xdon : ∀ p : Q, ∀ t : T, ∀ r : R,
    core (order p) r≠.inr (label (xsend p t)) := by decide +kernel

def ordinary (p : Q) : TailActual.Route (order p) paint tag where
  owner := .inr p
  extra := some (.inr p)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  core := emb _
  coreColors := ccol _
  coreReceivers := cavoid _
  donorSafe := xold p
  send := ⟨fun t => .inr (label (xsend p t)),fun u v e =>
    xinj p u v (label_inj (Sum.inr.inj e))⟩
  color := ⟨xsend p,fun u v => xinj p u v⟩
  colors := fun t => label_eq (xsend p t)
  extraMarked := fun _ => rfl
  ownerSafe := fun t e => xowner p t (Sum.inr.inj e)
  sendRecv := fun _ _ => by simp
  sendDonor := fun t r => Ne.symm (xdon p t r)

def solo : TailActual.Route (.inr 1) paint tag where
  owner := replacement 0
  extra := none
  extraKind := Or.inr rfl
  extraPair := rfl
  recvSafe := by decide +kernel
  core := emb _
  coreColors := ccol _
  coreReceivers := cavoid _
  donorSafe := by decide +kernel
  send := ⟨fun t => .inr (label (index t)),fun _ _ e =>
    index_inj (label_inj (Sum.inr.inj e))⟩
  color := ⟨index,index_inj⟩
  colors := fun t => label_eq (index t)
  extraMarked := by decide +kernel
  ownerSafe := by decide +kernel
  sendRecv := by decide +kernel
  sendDonor := by decide +kernel

def twin : TwinTail.Route (.inr 0) paint tag where
  owner := replacement 3
  other := .inr (label 4)
  diff := by decide +kernel
  extraPair := rfl
  otherPair := rfl
  recvSafe := by decide +kernel
  recvOther := by decide +kernel
  core := emb _
  coreColors := ccol _
  coreReceivers := cavoid _
  donorSafe := by decide +kernel
  donorOther := by decide +kernel
  send := ⟨fun _ => .inr (label 3),fun _ _ _ => Subsingleton.elim _ _⟩
  color := ⟨fun _ => 3,fun _ _ _ => Subsingleton.elim _ _⟩
  colors := fun _ => label_eq 3
  extraMarked := by decide +kernel
  ownerSafe := by decide +kernel
  otherSafe := by decide +kernel
  sendRecv := by decide +kernel
  sendDonor := by decide +kernel

def plan : ∀ k : K, TailActual.Route k paint tag ⊕ TwinTail.Route k paint tag
  | .inl i => .inl (ordinary (.inl i))
  | .inr ⟨0,_⟩ => .inr twin
  | .inr ⟨1,_⟩ => .inl solo
  | .inr ⟨2,_⟩ => .inl (ordinary (label 4))
  | .inr ⟨3,_⟩ => .inl (ordinary (label 3))
  | .inr ⟨4,_⟩ => .inl (ordinary (label 2))

theorem nineteen : GridSpan 4 19 26 43 := slices (by decide : 0<2) paint plan

theorem fifth_except_four_all (b : ℕ) (hb : 19≤b) (hr : b%7≠4) :
    GridSpan 4 b (b+7) (expected 4 b (b+7)) := by
  by_cases h : b=19
  · subst b; exact nineteen
  · exact fifth_except_four b (by omega) hr

#print axioms nineteen
#print axioms fifth_except_four_all
end
end RectangularH3.OneSided.Many.Fifth.Five.Nineteen
