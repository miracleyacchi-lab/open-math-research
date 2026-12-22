import Seven7717CutP350711
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107

/-- Negative facts obtained by projection from the actual named P36 Scope;
no alternate list of hits is introduced. -/
theorem p36_scope_small_deficit_ancestor_facts0812 {a b c : ℕ}
    (hp : scopeAfterSeven77170711 a b c) :
    ¬allBoundaryMatchingHit0702 a b c ∧
    ¬allPencilSpareHit0243 a b c ∧
    (a=5 → b=5 → c=6 → False) ∧
    (a=5 → 10≤b → c=b+1 → False) := by
  have hP32 : scopeAfterEvenFiveBottom0450 a b c := hp.1.1.1.1
  have hP26 : scopeAfterLowerOddBoundary0225 a b c := hP32.1.1.1.1.1.1
  have hMatch : ¬allBoundaryMatchingHit0702 a b c := hP26.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2
  have hSpare : ¬allPencilSpareHit0243 a b c := hP26.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2
  have hfirst : ¬firstAxis556Hit2113 a b c := hP26.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2
  refine ⟨hMatch,hSpare,?_,?_⟩
  · intro ha hb hc
    subst a; subst b; subst c
    exact hfirst rfl
  · intro ha hb hc
    subst a
    let m := b/2
    have hm : 5≤m := by dsimp [m]; omega
    have hpar : b%2=0 ∨ b%2=1 := by omega
    rcases hpar with he|ho
    · have hbe : b=2*m := by dsimp [m]; omega
      exact hP32.2.2 ⟨m,hm,rfl,hbe,by omega⟩
    · have hbo : b=2*m+1 := by dsimp [m]; omega
      exact hP32.1.2.2 ⟨m,hm,rfl,hbo,by omega⟩

#print axioms p36_scope_small_deficit_ancestor_facts0812
end RectangularH3.Backwards107
