import PairLocal28

namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {m n d e : ℕ} [NeZero m]
abbrev Full (m n d e : ℕ) := Pad m n (Fin d ⊕ Fin e)

def keep : Fin d ↪ Full m n d e where
  toFun i := .inr (.inl i)
  inj' _ _ h := Sum.inl.inj (Sum.inr.inj h)

theorem hit_local (g : Full m n d e → Fin m) (tag : Tags m (Full m n d e))
    (hg : g ∘ Sum.inl=group) (ht : ∀ k i, tag (.inl (.inl (k,i)))=k)
    (k : Bucket m) (hw : m≤2*n) (he : e≤2)
    (u : Fin d ⊕ Fin e) (j : Fin m) (hu : g (.inr u)=j)
    (extra : tag (.inl (.inr u))=k ∨ tag (.inr j)=k)
    (s : Option (Full m n d e) → ℂ) (hs : Function.Injective s)
    (l : Full m n d e → ℂ) (hl : Function.Injective l) :
    ∃ v, Local g tag k keep s l v := by
  let t := indicator d e
  let v := locParam hw k
  refine ⟨stripe u t v,?_⟩
  intro f h hf H
  have hz := old_cleared g tag hg ht k hw s hs l hl u t f h hf H
  have hy : project (fun _ => 1) f=0 := by
    funext p
    have hh : h (.inl p)=0 := by simpa [project] using congrFun hz p
    simp [project,hf,hh]
  have hp (y : Full m n d e → ℂ) (y0 : project (fun _ => 1) y=0)
      (hy' : ∀ i, tag (pick j i)=k → markFirst (mask g j (stripe u t v)) i y=0) :
      sharedDot t (y ∘ Sum.inr)=0 := by
    rcases extra with ha | ha
    · exact ((stripe_hit g j u t v y).trans (if_pos hu)).symm.trans (hy' (some (.inr u)) ha)
    · exact neg_eq_zero.mp ((stripe_neg g j u t v y y0 hu).symm.trans (hy' none ha))
  have hx := indicator_kill he l hl f h hf
    (hp h hz (fun i hi => (H j i hi).1))
    (hp f hy (fun i hi => (H j i hi).2.1))
  rintro (p|i|i) hfree
  · simpa [project] using congrFun hz p
  · exact (hfree ⟨i,rfl⟩).elim
  · exact hx i

variable {T : Type*} [Fintype T] [DecidableEq T]

def tint (a : Fin m ↪ T) : Pad m n T → Fin m :=
  Sum.elim group (Function.invFun a)

def stamp (b : Fin 2 ↪ T) : Tags m (Pad m n T) :=
  Sum.elim (Sum.elim Prod.fst (fun p => .inl (Function.invFun b p))) Sum.inr

theorem both (a : Fin m ↪ T) (b : Fin 2 ↪ T) (k : Bucket m) :
    ∃ u j, tint (n:=n) a (.inr u)=j ∧
      (stamp (m:=m) (n:=n) b (.inl (.inr u))=k ∨ stamp (n:=n) b (.inr j)=k) := by
  cases k with
  | inl i =>
    exact ⟨b i,_,rfl,Or.inl (congrArg Sum.inl (Function.leftInverse_invFun b.injective i))⟩
  | inr j =>
    exact ⟨a j,j,Function.leftInverse_invFun a.injective j, Or.inr rfl⟩

#print axioms hit_local
#print axioms both
end
end RectangularH3.OneSided.Many.Pair
