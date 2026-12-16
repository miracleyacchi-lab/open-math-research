import A4SlotExtension

/-! Identify 4n+3 coordinates with one missing corner of the equal
four-slot layout on 4n+4 coordinates. This is only a local witness,
not a specialization of a spanning tensor. -/
namespace RectangularH3.OneSided.Twin.Trim
open scoped BigOperators
noncomputable section
variable {T : Type*} [Fintype T]
abbrev Three (T : Type*) := Wide T (Fin 3)
abbrev Full (T : Type*) := Quad (Option T)
def codes (j : Fin 3) : Fin 2 × Fin 2 :=
  if j=0 then (0,0) else if j=1 then (0,1) else (1,0)
def corner : Full T := (1,1,none)
def inc : Three T → Full T :=
  Sum.elim (fun p => (p.1,p.2.1,some p.2.2))
    (fun j => ((codes j).1,(codes j).2,none))
def key (i : Option (Three T)) : Full T := i.elim corner inc

omit [Fintype T] in
theorem inc_ne (i : Three T) : inc i ≠ corner := by
  cases i with
  | inl p => simp [inc,corner]
  | inr j => fin_cases j <;> simp [inc,corner,codes]

omit [Fintype T] in
theorem inc_inj : Function.Injective (inc (T:=T)) := by
  rintro (⟨u,w,i⟩|a) (⟨x,y,j⟩|b) h
  · simpa [inc] using h
  · simp [inc] at h
  · simp [inc] at h
  · fin_cases a <;> fin_cases b <;> simp [inc,codes] at h ⊢

omit [Fintype T] in
theorem key_inj : Function.Injective (key (T:=T)) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (inc_ne _ h.symm).elim
  · exact (inc_ne _ h).elim
  · exact congrArg some (inc_inj h)

def perm : Option (Three T) ≃ Full T :=
  Equiv.ofBijective key ((Fintype.bijective_iff_injective_and_card key).mpr
    ⟨key_inj,by simp [Three,Wide,Full,Quad,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_option];omega⟩)

theorem total (f : Full T → ℂ) : ∑ p, f p = f corner + ∑ j : Three T, f (inc j) := by
  rw [← perm.sum_comp f,Fintype.sum_option]
  rfl

def extend (f : Three T → ℂ) : Full T → ℂ :=
  fun p => (perm.symm p).elim 0 f

@[simp] theorem ext_inc (f : Three T → ℂ) (p : Three T) : extend f (inc p)=f p := by
  change extend f (perm (some p)) = _
  simp [extend]

@[simp] theorem ext_corner (f : Three T → ℂ) : extend f corner=0 := by
  change extend f (perm none) = _
  simp [extend]

def embed : Option (Three T) → Option (Full T) := Option.map inc

omit [Fintype T] in
theorem embed_inj : Function.Injective (embed (T:=T)) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · cases h
  · cases h
  · exact congrArg some (inc_inj (Option.some.inj h))

#print axioms total
#print axioms ext_corner
end
end RectangularH3.OneSided.Twin.Trim
