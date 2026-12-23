import AxisGraphCapacity
import AxisGraphGaleDirect1302

namespace RectangularH3.AxisGraph
noncomputable section

def MarkCount1338 {t f : ℕ} (mark : Fin t→Fin f) (g : Fin f) : ℕ :=
  Fintype.card {i : Fin t // mark i=g}

abbrev UnmarkedColour1338 {t f : ℕ} (mark : Fin t→Fin f) :=
  {g : Fin f // ¬∃ i,mark i=g}

def UnmarkedCount1338 {t f : ℕ} (mark : Fin t→Fin f) : ℕ := by
  classical
  exact Fintype.card (UnmarkedColour1338 mark)

/-- The actual mark allocation need not be periodic in the colour labels.
Each nonempty colour uses its marked slots, and each empty colour is
assigned one reserved real representative. Auxiliary and true slots are
then embedded together; the same p serves every Gale row. -/
theorem slot_colour_multi1338 {t f b x k : ℕ}
    (hp : 0 < f) (mark : Fin t→Fin f)
    (D : Fin f → ℕ) (hslots : ∑ g,D g ≤ b+x)
    (hroom : ∀ g,MarkCount1338 mark g ≤ D g ∧ 0<D g)
    (hbase : t+UnmarkedCount1338 mark≤b)
    (hbudget : ∀ g,t-MarkCount1338 mark g ≤ k*(D g+1)) :
    ∃ s : Fin t ↪ Fin b, ∃ p : Fin b ⊕ Fin x → Fin f, ∃ r : Fin f → Fin b,
      (∀ g, p (.inl (r g)) = g) ∧ GaleCapacity (J:=Fin k) (realMarks s (Fin x)) p := by
  classical
  let Need := Σ g : Fin f, Fin (D g)
  let Q := Fin b ⊕ Fin x
  let P := Fin t ⊕ UnmarkedColour1338 mark
  obtain ⟨e⟩ : Nonempty (Need ↪ Q) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Need,Q,Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum] using hslots)
  let fib (g : Fin f) : {i : Fin t // mark i=g} ↪ Fin (D g) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hroom g).1)
  let fiberEmbed : (Σ g : Fin f, {i : Fin t // mark i=g}) ↪ Need :=
    ⟨fun z => ⟨z.1,fib z.1 z.2⟩, by
      rintro ⟨g,i⟩ ⟨h,j⟩ he
      have hg : g=h := congrArg Sigma.fst he
      subst h
      apply congrArg (Sigma.mk g)
      apply (fib g).injective
      exact eq_of_heq (Sigma.mk.inj he).2⟩
  let markEmbed : Fin t ↪ Need := (Equiv.sigmaFiberEquiv mark).symm.toEmbedding.trans fiberEmbed
  have hme (i : Fin t) : (markEmbed i).1=mark i := rfl
  let u : P ↪ Need := ⟨Sum.elim markEmbed (fun g=>⟨g.val,⟨0,(hroom g.val).2⟩⟩),by
    rintro (i|g) (j|h) he
    · exact congrArg Sum.inl (markEmbed.injective he)
    · exfalso
      apply h.property
      exact ⟨i,(hme i).symm.trans (congrArg Sigma.fst he)⟩
    · exfalso
      apply g.property
      exact ⟨j,(hme j).symm.trans (congrArg Sigma.fst he.symm)⟩
    · exact congrArg Sum.inr (Subtype.ext (congrArg Sigma.fst he))⟩
  obtain ⟨l⟩ : Nonempty (P ↪ Fin b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [P,UnmarkedCount1338] using hbase)
  let l' : P ↪ Q := ⟨fun i=>Sum.inl (l i),fun _ _ he=>l.injective (Sum.inl.inj he)⟩
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ u) l'
    (e.injective.comp u.injective) l'.injective
  let z := σ ∘ e
  have hz := σ.injective.comp e.injective
  let p : Q → Fin f := Function.extend z Sigma.fst (fun _=>⟨0,hp⟩)
  have he (a : Need) : p (z a)=a.1 := hz.extend_apply _ _ _
  have hmark (i : P) : p (.inl (l i))=(u i).1 := by
    have hh : z (u i)=Sum.inl (l i) := hσ i
    rw [←hh,he]
  let s : Fin t ↪ Fin b := ⟨fun i=>l (.inl i),fun _ _ he=>Sum.inl.inj (l.injective he)⟩
  let r (g : Fin f) : Fin b :=
    if h : ∃ i,mark i=g then l (.inl (Classical.choose h)) else l (.inr ⟨g,h⟩)
  refine ⟨s,p,r,?_,?_⟩
  · intro g
    unfold r
    split
    · rename_i h
      rw [hmark]
      exact (hme (Classical.choose h)).trans (Classical.choose_spec h)
    · rw [hmark]
      rfl
  · intro g
    let all : Fin (D g) ↪ Slots p g :=
      ⟨fun k=>⟨z ⟨g,k⟩,he _⟩,fun _ _ h=>by
        have h' := hz (congrArg Subtype.val h)
        exact eq_of_heq (Sigma.mk.inj h').2⟩
    have hsl : D g ≤ Fintype.card (Slots p g) := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding all
    have hm : (fun i : Fin t=>p (realMarks s (Fin x) i))=mark := by
      funext i
      exact (hmark (.inl i)).trans (hme i)
    have hn : Fintype.card (Outside (realMarks s (Fin x)) p g)=t-MarkCount1338 mark g := by
      have hcompl := Fintype.card_subtype_compl
        (fun i : Fin t=>p (realMarks s (Fin x) i)=g)
      rw [Fintype.card_fin] at hcompl
      refine hcompl.trans ?_
      apply congrArg (t-·)
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i=>
        iff_of_eq (congrArg (·=g) (congrFun hm i))))
    rw [hn]
    simp only [Fintype.card_fin]
    exact (hbudget g).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsl 1))
#print axioms slot_colour_multi1338
end
end RectangularH3.AxisGraph
