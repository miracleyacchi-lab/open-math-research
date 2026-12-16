import FourthGapPalette

namespace RectangularH3.OneSided.Many.TailPlus.Fourth
noncomputable section

def ord4 : Q 2 → Bucket 4 := Sum.elim Sum.inl (Sum.inr ∘ small (by decide))

def dep4 (d : Fin 4) : Bucket 4 := if d.val<2 then .inr 2 else .inr 3

def sendDep4 (right : Bool) (i : Fin 2) : Q 2 :=
  idx (by decide) ⟨i.val+(if right then 2 else 0),by have hi := i.isLt; cases right <;> simp <;> omega⟩

theorem sendDep4_val (right : Bool) (i : Fin 2) :
    (palette (sendDep4 right i)).val = i.val + (if right then 2 else 0) := by
  rw [sendDep4,palette_idx]

theorem sendDep4_inj (right : Bool) : Function.Injective (palette ∘ sendDep4 right) := by
  intro i j he
  have h := congrArg (fun k : Fin 4 => k.val) he
  simp only [Function.comp_apply,sendDep4_val] at h
  exact Fin.ext (by omega)

theorem dep4_left (i : Fin 2) : dep4 (palette (sendDep4 false i))=.inr 2 := by
  unfold dep4
  rw [sendDep4_val]
  have hi := i.isLt
  simp [hi]

theorem dep4_right (i : Fin 2) : dep4 (palette (sendDep4 true i))=.inr 3 := by
  unfold dep4
  rw [sendDep4_val]
  have he : ¬ i.val+2 < 2 := by omega
  simp [he]

def ordR4 {n : ℕ} (h : 4≤2*n) (p : Q 2) :
    Route h (ord4 p) (extendGroup (n:=n) palette) (extendMark ord4 dep4) :=
  ordRoute h palette ord4 dep4 p (sendShift (by decide) p)
    (sendShift_color_inj (by decide) (by decide) p)
    (sendShift_ne (by decide) (by decide) p)

def routes4 {n : ℕ} (h : 4≤2*n) :
    ∀ k : Bucket 4, Route h k (extendGroup (n:=n) (palette (t:=2))) (extendMark ord4 dep4)
  | .inl i => ordR4 h (.inl i)
  | .inr j => by
    by_cases h0 : j=0
    · subst j
      exact ordR4 h (.inr 0)
    by_cases h1 : j=1
    · subst j
      exact ordR4 h (.inr 1)
    by_cases h2 : j=2
    · subst j
      exact depRoute h palette ord4 dep4 2 (sendDep4 false) (sendDep4_inj false)
        (by decide +kernel) dep4_left
    have hv0 : j.val≠0 := fun e => h0 (Fin.ext e)
    have hv1 : j.val≠1 := fun e => h1 (Fin.ext e)
    have hv2 : j.val≠2 := fun e => h2 (Fin.ext e)
    have hv : j=3 := Fin.ext (by have hi := j.isLt;change j.val=3;omega)
    subst j
    exact depRoute h palette ord4 dep4 3 (sendDep4 true) (sendDep4_inj true)
      (by decide +kernel) dep4_right

theorem fourth_gap_four (b : ℕ) (hb : 13≤b) (hd : b%6=4) :
    GridSpan 4 b (b+6) (expected 4 b (b+6)) := by
  have h : 4≤2*(b/6) := by omega
  have he : b=6*(b/6)+2+2 := by omega
  exact route_grid b hb he h palette ord4 dep4 (routes4 h)

#print axioms fourth_gap_four
end
end RectangularH3.OneSided.Many.TailPlus.Fourth
