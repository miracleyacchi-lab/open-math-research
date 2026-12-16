import TailPlusGrid

namespace RectangularH3.OneSided.Many.TailPlus
noncomputable section
set_option linter.unusedSectionVars false

abbrev Q4 := Tail (Fin 2)

def small3 (i : Fin 2) : Fin 3 := ⟨i.val,by have := i.isLt;omega⟩

def tailColor4 : Q4 → Fin 3
  | .inl i => small3 i
  | .inr i => if i=0 then 2 else 0

def tailMark4 : Q4 → Bucket 3 := Sum.elim Sum.inl (Sum.inr ∘ small3)

def group4 {n : ℕ} : Wide 3 n (Fin 2) → Fin 3 :=
  Sum.elim group tailColor4

def mark4 {n : ℕ} : Labels (Wide 3 n (Fin 2)) 3 → Bucket 3 :=
  Sum.elim (Sum.elim Prod.fst tailMark4)
    (fun j => if j=2 then .inl 0 else .inr 2)

def source4 (q : Q4) (t : Fin 2) : Q4 :=
  if q = .inl 0 ∨ q = .inr 1 then
    if t=0 then .inl 1 else .inr 0
  else if q = .inl 1 then
    if t=0 then .inl 0 else .inr 0
  else if t=0 then .inl 0 else .inl 1

theorem send4_ne' : ∀ (q : Q4) (t : Fin 2), source4 q t ≠ q := by decide +kernel

theorem color4_inj' :
    ∀ (q : Q4) (t t' : Fin 2), tailColor4 (source4 q t) = tailColor4 (source4 q t') → t=t' := by
  decide +kernel

def ordinary4 {n : ℕ} (h : 3≤2*n) (q : Q4) :
    Route h (tailMark4 q) (group4 (n:=n)) mark4 where
  owner := .inr q
  extra := some (.inr q)
  extraKind := Or.inl rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  donorSafe := fun _ => by simp
  send := ⟨source4 q,fun _ _ e => color4_inj' q _ _ (congrArg tailColor4 e)⟩
  color := ⟨tailColor4 ∘ source4 q,fun _ _ => color4_inj' q _ _⟩
  colors := fun _ => rfl
  extraMarked := fun _ => rfl
  ownerSafe := fun t e => send4_ne' q t (Sum.inr.inj e)

def spare4 (t : Fin 2) : Q4 := if t=0 then .inr 1 else .inl 1

theorem spare4_color (t : Fin 2) : tailColor4 (spare4 t) = small3 t := by
  fin_cases t <;> decide +kernel

def dependent4 {n : ℕ} (h : 3≤2*n) :
    Route h (.inr 2) (group4 (n:=n)) mark4 where
  owner := .inr (.inl 0)
  extra := none
  extraKind := Or.inr rfl
  extraPair := rfl
  recvSafe := fun _ => by simp
  donorSafe := fun _ => by simp
  send := ⟨spare4,fun i j e => Fin.ext (congrArg (fun i : Fin 3 => i.val)
    ((spare4_color i).symm.trans ((congrArg tailColor4 e).trans (spare4_color j))))⟩
  color := ⟨small3,fun _ _ e => Fin.ext (congrArg (fun i : Fin 3 => i.val) e)⟩
  colors := spare4_color
  extraMarked := fun i => by fin_cases i <;> rfl
  ownerSafe := fun i e => (show spare4 i ≠ .inl 0 from by fin_cases i <;> decide +kernel)
    (Sum.inr.inj e)

def routes4 {n : ℕ} (h : 3≤2*n) :
    ∀ k : Bucket 3, Route h k (group4 (n:=n)) mark4
  | .inl i => ordinary4 h (.inl i)
  | .inr j => by
    by_cases h0 : j=0
    · subst j
      exact ordinary4 h (.inr 0)
    by_cases h1 : j=1
    · subst j
      exact ordinary4 h (.inr 1)
    have h₀ : j.val≠0 := fun e => h0 (Fin.ext e)
    have h₁ : j.val≠1 := fun e => h1 (Fin.ext e)
    have h₂ : j=2 := Fin.ext (by
      have hj := j.isLt
      change j.val=2
      omega)
    subst j
    exact dependent4 h

theorem third_gap_four_from_fourteen (b : ℕ) (hb : 14≤b) (hd : b%5=4) :
    GridSpan 4 b (b+5) (expected 4 b (b+5)) := by
  have he : b = 5*(b/5)+4 := by omega
  have hn : 0<b/5 := by omega
  have h : 3 ≤ 2*(b/5) := by omega
  have hh := slices hn h group4 mark4 (fun _ => rfl) (fun _ _ => rfl) (routes4 h)
  change GridSpan 4 b (b+3+2) (expected 4 b (b+3+2))
  rw [(long_rank_iff b 3 (by omega)).mpr (by omega),he]
  simpa only [Fintype.card_fin] using hh

#print axioms third_gap_four_from_fourteen
end
end RectangularH3.OneSided.Many.TailPlus
