import QRGroupedTargetSampleV4_2039
/- Exact shared receiver tuple, reusing independently accepted coordinate sample. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {K A B G:Type*} [Field K] [Infinite K]
variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B]
variable {q s:ℕ}


/-- A single common original target family spans every accessible group
    row. Nonzero polynomial opens are taken in the same factor variables,
    including the fixed-mark directions, not in separate quotients. -/
theorem qrAllGroupTargetSpan2039
    (fixed:Fin s↪A×B) (good:G→Finset (A×B))
    (cap:∀g,Nat.card {d:A×B // d∉good g ∧ d∉Set.range fixed}≤q) :
    ∃ u:qrTargetVars2039 q A B→K,∀g,
      Function.Surjective ((qrTargetSpanPoly2039 fixed (good g)).map (eval u)).mulVec := by
  classical
  let M (g:G):Matrix (A×B) ((Fin q⊕Fin s)⊕↥(good g)) (MvPolynomial (qrTargetVars2039 q A B) K):=
    qrTargetSpanPoly2039 fixed (good g)
  have h (g:G):∃u:qrTargetVars2039 q A B→K,
      Function.Surjective ((M g).map (eval u)).mulVec :=
    qrTargetSpanSample2039 (K:=K) fixed (good g) (cap g)
  obtain ⟨u,_,hu⟩:=common_polynomial_surjective M h
    (1:MvPolynomial (qrTargetVars2039 q A B) K) one_ne_zero
  exact ⟨u,hu⟩


#print axioms qrAllGroupTargetSpan2039
end
end RectangularH3.FBOriginalV24
