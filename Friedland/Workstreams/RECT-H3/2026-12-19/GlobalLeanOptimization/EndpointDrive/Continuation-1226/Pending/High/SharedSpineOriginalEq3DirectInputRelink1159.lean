import SharedSpineNormalAffineGenuineSchubertRelink1159

namespace RectangularH3.SharedSpine
open Matrix Module LinearMap
variable {K B D : Type} [Field K]
variable {b₀ k f d : ℕ}

theorem own_restriction_from_original_cross
    (hfd : f ≤ d) (batch : Fin k → B)
    (x : NormalFrameAffineVars b₀ k f d D → K)
    (hother : ∀ j, ∃ g, g ≠ batch j)
    (h : ∀ (j : Fin k) (g : B), g ≠ batch j →
      LinearIndependent K
          (fun (a : NormalScalarCrossRows batch g d f) (y : Fin b₀) =>
            let p := scalarCrossOriginalIndex hfd batch g j a
            x (.inr (.inl (p.1,.inl y,p.2))))) :
    (∀ i : Fin k, LinearIndependent K
      (fun l : Fin d => fun y : Fin b₀ => affineNormalDecodedH x i (.inl y) l)) ∧
    (∀ (j : Fin k) (g : B), g ≠ batch j →
      LinearIndependent K (Sum.elim (fun l : Fin d => fun y : Fin b₀ =>
          affineNormalDecodedH x j (.inl y) l)
        (fun t : {i : Fin k // batch i = g} × Fin f => fun y : Fin b₀ =>
          affineNormalDecodedH x t.1.val (.inl y) (Fin.castLE hfd t.2)))) := by
  constructor
  · intro j
    obtain ⟨g,hg⟩ := hother j
    exact (h j g hg).comp Sum.inl Sum.inl_injective
  · intro j g hg
    convert h j g hg using 1
    funext a y
    cases a <;> rfl

#print axioms own_restriction_from_original_cross
end RectangularH3.SharedSpine
