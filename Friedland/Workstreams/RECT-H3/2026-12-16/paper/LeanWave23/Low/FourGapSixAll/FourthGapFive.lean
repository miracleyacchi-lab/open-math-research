import FourthGapPalette

namespace RectangularH3.OneSided.Many.TailPlus.Fourth
noncomputable section

def ord5 : Q 3 → Bucket 4 := Sum.elim Sum.inl (Sum.inr ∘ small (by decide))
def dep5 : Fin 4 → Bucket 4 := fun _ => .inr 3

def sendDep5 (i : Fin 3) : Q 3 :=
  idx (by decide) (small (by decide) i)

theorem sendDep5_inj : Function.Injective (palette ∘ sendDep5) := by
  intro i j he
  have h := congrArg (fun k : Fin 4 => k.val) he
  simp only [Function.comp_apply,sendDep5,palette_idx,small] at h
  exact Fin.ext h

def ordR5 {n : ℕ} (h : 4≤2*n) (p : Q 3) :
    Route h (ord5 p) (extendGroup (n:=n) palette) (extendMark ord5 dep5) :=
  ordRoute h palette ord5 dep5 p (sendShift (by decide) p)
    (sendShift_color_inj (by decide) (by decide) p)
    (sendShift_ne (by decide) (by decide) p)

def routes5 {n : ℕ} (h : 4≤2*n) :
    ∀ k : Bucket 4, Route h k (extendGroup (n:=n) (palette (t:=3))) (extendMark ord5 dep5)
  | .inl i => ordR5 h (.inl i)
  | .inr j => by
    by_cases h0 : j=0
    · subst j
      exact ordR5 h (.inr 0)
    by_cases h1 : j=1
    · subst j
      exact ordR5 h (.inr 1)
    by_cases h2 : j=2
    · subst j
      exact ordR5 h (.inr 2)
    have hv0 : j.val≠0 := fun e => h0 (Fin.ext e)
    have hv1 : j.val≠1 := fun e => h1 (Fin.ext e)
    have hv2 : j.val≠2 := fun e => h2 (Fin.ext e)
    have hv : j=3 := Fin.ext (by have hi := j.isLt;change j.val=3;omega)
    subst j
    exact depRoute h palette ord5 dep5 3 sendDep5 sendDep5_inj rfl (fun _ => rfl)

theorem fourth_gap_five (b : ℕ) (hb : 13≤b) (hd : b%6=5) :
    GridSpan 4 b (b+6) (expected 4 b (b+6)) := by
  have h : 4≤2*(b/6) := by omega
  have he : b=6*(b/6)+2+3 := by omega
  exact route_grid b hb he h palette ord5 dep5 (routes5 h)

#print axioms fourth_gap_five
end
end RectangularH3.OneSided.Many.TailPlus.Fourth
