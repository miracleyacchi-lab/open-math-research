import ThirdG9NativeOrderedEdges1034
import ThirdG9NormalizedFamily0945

namespace RectangularH3.ThirdG9
noncomputable section

/-- The exact ordinary columns of a physical receiver bin after the three
normalization labels have been removed. Their sources and Boolean directions
remain indices of literal original columns. -/
abbrev G9NormalizedNativeBin1034 {R c : ℕ} {B : Type*}
    (own : Fin R → Fin c) (key : Equiv.Perm (Fin R))
    (S : Finset (Fin R)) (star : Fin R → Option B) (p : B) :=
  { e : G9NativeOrderedEdges1034 own key //
      e.1.val.1 ∈ S ∧ e.1.val.2 ∈ S ∧ star e.1.val.1 = some p }

def g9NormalizedNativeL1034 {R c : ℕ} {B : Type*}
    {own : Fin R → Fin c} {key : Equiv.Perm (Fin R)}
    {S : Finset (Fin R)} {star : Fin R → Option B} {p : B}
    (e : G9NormalizedNativeBin1034 own key S star p) : Fin S.card :=
  (g9RestrictedChronological0453 key S).symm ⟨e.val.1.val.1,e.property.1⟩

def g9NormalizedNativeK1034 {R c : ℕ} {B : Type*}
    {own : Fin R → Fin c} {key : Equiv.Perm (Fin R)}
    {S : Finset (Fin R)} {star : Fin R → Option B} {p : B}
    (e : G9NormalizedNativeBin1034 own key S star p) : Fin S.card :=
  (g9RestrictedChronological0453 key S).symm ⟨e.val.1.val.2,e.property.2.1⟩

/-- Actual normalized hEdges: construct the two original columns and read
them back through the chronological index of the retained labels. -/
theorem g9_normalized_native_bin_hEdges1034 {R c : ℕ} {B : Type*}
    (own : Fin R → Fin c) (key : Equiv.Perm (Fin R)) (S : Finset (Fin R))
    (star : Fin R → Option B) (p : B) (part : ℕ → Fin c) (sel : ℕ → Prop)
    (hPart : ∀ i : Fin S.card, part i.val=own (g9RestrictedChronological0453 key S i).val)
    (hSel : ∀ i : Fin S.card, sel i.val → star (g9RestrictedChronological0453 key S i).val=some p) :
    let E := G9NormalizedNativeBin1034 own key S star p
    let l : E → Fin S.card := g9NormalizedNativeL1034
    let k : E → Fin S.card := g9NormalizedNativeK1034
    let rev : E → Bool := fun e => e.val.2
    ∀ i j : Fin S.card, i < j → sel i.val → part i.val=part j.val →
      (∃ e, (if rev e then (k e,l e) else (l e,k e))=(i,j)) ∧
      (∃ e, (if rev e then (k e,l e) else (l e,k e))=(j,i)) := by
  dsimp only
  intro i j hij hsi hp
  let ord := g9RestrictedChronological0453 key S
  have ho : own (ord i).val=own (ord j).val :=
    (hPart i).symm.trans (hp.trans (hPart j))
  have hlt := g9_restricted_chronological_key_strict0453 key S hij
  let e : {q : Fin R × Fin R // key q.1 < key q.2 ∧ own q.1=own q.2} :=
    ⟨((ord i).val,(ord j).val),hlt,ho⟩
  let pick (d : Bool) : G9NormalizedNativeBin1034 own key S star p :=
    ⟨(e,d),(ord i).property,(ord j).property,hSel i hsi⟩
  have hl (d) : g9NormalizedNativeL1034 (pick d)=i := ord.symm_apply_apply i
  have hk (d) : g9NormalizedNativeK1034 (pick d)=j := ord.symm_apply_apply j
  exact ⟨⟨pick false, by change (g9NormalizedNativeL1034 (pick false),_)=(i,j)
                         rw [hl,hk]⟩,
         ⟨pick true, by change (g9NormalizedNativeK1034 (pick true),_)=(j,i)
                        rw [hl,hk]⟩⟩

#print axioms g9_normalized_native_bin_hEdges1034
end
end RectangularH3.ThirdG9
