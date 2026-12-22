import X2ShortFullMenu0711
namespace RectangularH3.X2
open Matrix RectangularH3.X1
variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC V : G→Type*}
variable [∀u,Fintype (B u)]
local notation "F" => Site0203 B Q T
local notation "Marks[" i "," j "]" => coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j

/-- The literal menu (78) has the exact A/B delivery and the only
unscaled extra column is the protected star W′. All of these are
consequences of the original native labels and their actual projected
W′ disappearance, not new free column assumptions. -/
theorem short_full_menu_typed_guards0711
    (R : X2RawReceiver0134 K G I J B Q T W WP WC)
    (P : ∀g,(I→K)→ₗ[K](V g→K))
    (outA outB : G→G) (shift : ∀u,F u→K)
    (hBasic : ∀u l,shift u (.inl l)=0)
    (hMarked : ∀u l,shift u (.inr (.inr l))=0)
    (hKillStar : ∀u (t:T u) (w:WP u) (k:V (outB u)),
      (∑ l,R.wp u w l*((R.donor u).slope (.inl l)-(R.donor u).slope (.inr (.inr t)))⁻¹ *
        P (outB u) ((R.donor u).y (.inl l)) k)=0)
    (g i j : G) (hA : outA i=g) (hB : outB j=g)
    (s : Finset (rawBasic0134 (B:=B))) (se : Finset (Σu,Q u⊕T u)) :
    let E := ((Marks[i,j]⊕s)⊕se)
    let R₀ := shortCollapsedRaw0711 R
    let menu := shortFullMenu0711 R i j s se
    ∀ c : E,
      ((menu c).kind=1→shift (menu c).owner (menu c).mark=0) ∧
      ((menu c).kind=2→∃ l : Q (menu c).owner⊕T (menu c).owner,(menu c).mark=.inr l) ∧
      ((menu c).kind=1→ outA (menu c).owner=g) ∧
      ((menu c).kind=2→ outB (menu c).owner=g) ∧
      ((menu c).kind=1→ (∃ l : B (menu c).owner,(menu c).mark=.inl l) ∨
        ∀ k : V (outB (menu c).owner),
          (∑ l,(menu c).coeff l *
            ((R₀.donor (menu c).owner).slope (.inl l)-(R₀.donor (menu c).owner).slope (menu c).mark)⁻¹ *
            P (outB (menu c).owner) ((R₀.donor (menu c).owner).y (.inl l)) k)=0) := by
  classical
  intro E R₀ menu c
  rcases c with ((c|c)|c)
  · cases c with
    | inl c =>
      cases c with
      | basicOrd l => simp [menu,shortFullMenu0711]
      | specialOrd l => simp [menu,shortFullMenu0711]
      | basicDiff l w =>
        refine ⟨fun _=>hBasic i l,by simp [menu,shortFullMenu0711],fun _=>hA,by simp [menu,shortFullMenu0711],?_⟩
        exact fun _=>Or.inl ⟨l,rfl⟩
      | specialDiff l w =>
        refine ⟨fun _=>hMarked i l,by simp [menu,shortFullMenu0711],fun _=>hA,by simp [menu,shortFullMenu0711],?_⟩
        exact fun _=>Or.inr (hKillStar i l w)
    | inr c =>
      cases c with
      | routineOrd l => simp [menu,shortFullMenu0711]
      | specialOrd l => simp [menu,shortFullMenu0711]
      | routineDiff l w =>
        simp only [menu,shortFullMenu0711]
        refine ⟨by simp,fun _=>⟨.inl l,rfl⟩,by simp,fun _=>hB,?_⟩
        intro h
        exact ((by decide : (2:Fin 3)≠1) h).elim
      | specialDiff l w =>
        simp only [menu,shortFullMenu0711]
        refine ⟨by simp,fun _=>⟨.inr l,rfl⟩,by simp,fun _=>hB,?_⟩
        intro h
        exact ((by decide : (2:Fin 3)≠1) h).elim
  · simp [menu,shortFullMenu0711]
  · simp [menu,shortFullMenu0711]
#print axioms short_full_menu_typed_guards0711
end RectangularH3.X2
