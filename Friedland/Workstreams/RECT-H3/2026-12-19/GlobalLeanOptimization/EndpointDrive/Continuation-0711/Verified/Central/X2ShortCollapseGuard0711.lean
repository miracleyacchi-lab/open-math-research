import X2ShortFullMenu0711
namespace RectangularH3.X2
open Module Matrix

variable {G I J : Type} {B Q T W WP WC : G→Type}
variable [∀u,Fintype (Q u)]
local notation "F" => Site0203 B Q T

/-- The paper's routine collision has an actual finite η separation.
Only routine Q slopes are collapsed. Basic and marked slopes remain
at the original common point, and no basic difference divisor vanishes. -/
theorem short_collapse_guard0711
    (R : X2RawReceiver0134 ℂ G I J B Q T W WP WC)
    (hS : ∀ u,Function.Injective (R.donor u).slope)
    (hZero : ∀ u (l : B u),(R.donor u).slope (.inl l)≠R.anchor u)
    (hStar : ∀ u (l : T u),(R.donor u).slope (.inr (.inr l))≠R.anchor u) :
    let R₀ := shortCollapsedRaw0711 R
    ∃ shift : ∀u,F u→ℂ,
      (∀u l,shift u (.inl l)=0) ∧
      (∀u l,shift u (.inr (.inr l))=0) ∧
      (∀u (l : B u) (h : F u),(.inl l : F u)≠h →
        (R₀.donor u).slope (.inl l)≠(R₀.donor u).slope h) ∧
      ∀u (l h : F u),l≠h→(R₀.donor u).slope l=(R₀.donor u).slope h→shift u l≠shift u h := by
  classical
  intro R₀
  let shift (u : G) : F u→ℂ := fun
    | .inl _ => 0
    | .inr (.inr _) => 0
    | .inr (.inl q) => ((Fintype.equivFin (Q u) q).val+1 : ℕ)
  have hA (u : G) (l : B u) (h : F u) (hne : (.inl l : F u)≠h) :
      (R₀.donor u).slope (.inl l)≠(R₀.donor u).slope h := by
    rcases h with h|(h|h)
    · exact fun hh=>hne (hS u hh)
    · exact hZero u l
    · exact fun hh=>hne (hS u hh)
  refine ⟨shift,fun _ _=>rfl,fun _ _=>rfl,hA,?_⟩
  intro u l h hn he
  rcases l with l|(l|l)
  · exact (hA u l h hn he).elim
  · rcases h with h|(h|h)
    · exact (hA u h _ (Ne.symm hn) he.symm).elim
    · intro hs
      apply hn
      have hc : ((Fintype.equivFin (Q u) l).val+1 : ℕ)=((Fintype.equivFin (Q u) h).val+1 : ℕ) :=
        Nat.cast_injective hs
      have hf : Fintype.equivFin (Q u) l=Fintype.equivFin (Q u) h := Fin.ext (Nat.add_right_cancel hc)
      rw [(Fintype.equivFin (Q u)).injective hf]
    · exact (hStar u h he.symm).elim
  · rcases h with h|(h|h)
    · exact (hA u h _ (Ne.symm hn) he.symm).elim
    · exact (hStar u l he).elim
    · exact (hn (hS u he)).elim
#print axioms short_collapse_guard0711
end RectangularH3.X2
