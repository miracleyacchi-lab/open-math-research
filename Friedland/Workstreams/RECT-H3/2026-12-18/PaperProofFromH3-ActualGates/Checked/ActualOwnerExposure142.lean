import ActualOwnerRank142

namespace RectangularH3.FortyEight.Mixed
open Module MvPolynomial Submodule
noncomputable section
variable {r a b c n d : ℕ}

theorem actualOwnerExposure142 (V : Fin n → PairIndex a b ⊕ Fin c →
    MvPolynomial (Marks r a b c) ℂ) (i : Fin r)
    (hV : ∀ l z (g : Equiv.Perm (Fin r)), g i = i →
       ∀ q, eval (z ∘ markAction a b c g) (V l q) = eval z (V l q))
    (hr : b ≤ r) (hd : d + (1+n) ≤ b) (f : Fin d ↪ Fin r)
    (hf : i ∉ Set.range f) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      LinearIndependent ℂ ((span ℂ (insert (yAt z i)
        (Set.range (fun l j => eval z (V l (.inl (.inr j))))))).mkQ ∘ yAt z ∘ f)) := by
  let W : Rows (Marks r a b c) (Unit ⊕ Fin n) (Fin b) :=
    Sum.elim (fun _ => yRows133 i) (fun l j => V l (.inl (.inr j)))
  let ey : Fin r × Fin b ↪ Marks r a b c :=
    ⟨fun ij => .inl (ij.1,.inr ij.2), by rintro ⟨j,k⟩ ⟨l,m⟩ he; simpa using he⟩
  obtain ⟨e,he⟩ := expose (p := d) W yRows133 (axes_span hr ey) (by simpa using hd)
  have hYi (z : Marks r a b c → ℂ) : yAt z i ∈ span ℂ (Set.range (val W z)) := by
    apply subset_span
    refine ⟨.inl (),?_⟩
    exact congrFun (val_y133 z) i
  have hei : i ∉ Set.range e := by
    rintro ⟨l,hl⟩
    obtain ⟨z,hz⟩ := he.nonempty
    apply hz.ne_zero l
    simp only [Function.comp_apply,hl,val_y133]
    exact (Quotient.mk_eq_zero _).mpr (hYi z)
  have inj (e : Fin d ↪ Fin r) (h : i ∉ Set.range e) :
      Function.Injective (Sum.elim (fun _ : Unit => i) e) := by
    rintro (j|j) (l|l) hEq
    · exact congrArg Sum.inl (Subsingleton.elim j l)
    · exact False.elim (h ⟨l,hEq.symm⟩)
    · exact False.elim (h ⟨j,hEq⟩)
    · exact congrArg Sum.inr (e.injective hEq)
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_extending_pair _ _ (inj e hei) (inj f hf)
  have hgi : g i = i := hg (.inl ())
  have hge (l : Fin d) : g (e l) = f l := hg (.inr l)
  apply (generic_mark_reindex134 he g).mono
  intro z hz
  have hx : val yRows133 (z ∘ markAction a b c g) ∘ e = yAt z ∘ f := by
    funext l
    simp only [Function.comp_apply]
    rw [equiv_y133 g z (e l),hge,val_y133]
  have hW : val W (z ∘ markAction a b c g) = val W z := by
    funext q j
    cases q with
    | inl u => exact congrFun ((equiv_y133 g z i).trans (congrArg (val yRows133 z) hgi)) j
    | inr l => exact hV l z g hgi _
  have hQ : Set.range (val W z) =
      insert (yAt z i) (Set.range (fun l j => eval z (V l (.inl (.inr j))))) := by
    ext u
    constructor
    · rintro ⟨l|l,rfl⟩
      · exact Or.inl (congrFun (val_y133 z) i)
      · exact Or.inr ⟨l,rfl⟩
    · rintro (rfl|⟨l,rfl⟩)
      · exact ⟨.inl (),congrFun (val_y133 z) i⟩
      · exact ⟨.inr l,rfl⟩
  rwa [hW,hQ,hx] at hz

#print axioms actualOwnerExposure142
end
end RectangularH3.FortyEight.Mixed
