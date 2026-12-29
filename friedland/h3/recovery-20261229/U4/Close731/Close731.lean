import Rescue730
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 Backwards107.YearEnd CrossRange Eight
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 140000
variable {a b c : ℕ}

theorem eight731 (st:Strict a b c) (ha:48≤a) (lo:L a b<c) (big:7*L a b<deficit a b c)
    (hi:deficit a b c≤8*L a b) : GridSpan a b c (expected a b c) := by
  by_cases hb:120≤b
  · exact actualHighGrid668 a b c st ha lo (by omega) (.inr (.inl ⟨hb,hi⟩))
  have ab:=st.ordered₁
  obtain ⟨le,eq⟩:=top709 ha ab lo (by omega)
  let x:=expected a b c*L a b/deficit a b c
  have ex : deficit a b x=deficit a b c:=by unfold deficit;rw [eq]
  have xtop : x=expected a b x*L a b/deficit a b x:=by rw [eq,ex]
  have full:=top721 ha ab (by omega) (lo.trans_le le) (by rw [ex];exact big) (by rw [ex];exact hi) xtop
  exact grid_on_smaller_critical_plateau le eq.symm (complex_of_grid (full.elim id (rescue730 ha ab)))

theorem both731 (st:Strict a b c) (ha:48≤a) (lo:L a b<c) (big:6*L a b<deficit a b c)
    (hi:deficit a b c≤8*L a b) : GridSpan a b c (expected a b c) := by
  rcases le_or_gt (deficit a b c) (7*L a b) with h|h
  · exact seven709 st ha lo big h
  exact eight731 st ha lo h hi

def final731 (P : Scope) : Scope := fun a b c => final709 P a b c ∧ 8*L a b<deficit a b c

theorem reduced731 (P : Scope) : RootPortFourth198 P ↔ RootPortFourth198 (final731 P) := by
  refine (reduced709 P).trans ?_
  constructor
  · exact fun w a b c st p=>w st ⟨p.1.1,p.2⟩
  intro w a b c st p lo gap ha nh hard
  rcases le_or_gt (deficit a b c) (8*L a b) with hi|hi
  · exact eight731 st ha (by omega) p.1.2 hi
  exact w st ⟨⟨p.1,hi⟩,p.2⟩ lo gap ha nh hard

theorem retains731 (P : Scope) (h:final731 P a b c) : P a b c :=
  h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

def through731 (P : Scope) : Scope := fun a b c => P a b c ∧ deficit a b c≤8*L a b
theorem official731 (P : Scope) : RootPortFourth198 (through731 P) := by
  apply (reduced731 _).mpr
  intro a b c _ p
  have h:=retains731 (through731 P) p.1
  exact (not_lt_of_ge h.2 p.1.2).elim
#print axioms eight731
#print axioms both731
#print axioms reduced731
#print axioms official731
end RectangularH3.Upper.Ridge
