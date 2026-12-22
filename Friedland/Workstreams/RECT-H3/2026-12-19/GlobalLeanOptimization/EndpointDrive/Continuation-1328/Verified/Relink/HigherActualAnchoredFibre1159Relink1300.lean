import HigherT0CoreScalarFibre1159Relink1300
import HigherActualEdgeLiteralReadbackRelink1300

namespace RectangularH3.LowDeficit
open MvPolynomial

/-- An actual HIGHER block can be gauged to keep its initial row fixed:
the scalar polynomial is specialized on the anchored block table itself.
Its nonzero witness already has zero anchor increment. All simple edge
differences and the nonzero scalar fibre survive at one chosen table. -/
theorem higher_actual_anchored_fibre1159
    {G I V S : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (src dst : G → V) (diff : ∀ g, dst g ≠ src g)
    (anchor : V) (offset : V → Matrix I I ℂ)
    (P : MvPolynomial ((V × I × I) ⊕ S) ℂ)
    (f₀ : V × I × I → ℂ) (s₀ : S → ℂ)
    (h₀ : ∀ i j, f₀ (anchor,i,j) = 0)
    (hP : eval (Sum.elim f₀ s₀) P ≠ 0) :
    ∃ f : V × I × I → ℂ,
      (∀ i j, f (anchor,i,j) = 0) ∧
      (∀ g, (((higherEdgeAffineTable src dst offset g).map (eval f)).charpoly).Separable) ∧
      bind₁ (Sum.elim (fun i => C (f i)) X) P ≠ (0 : MvPolynomial S ℂ) := by
  let D := V × I × I
  let N : (D → ℂ) → D → ℂ := fun f (v,i,j) => f (v,i,j) - f (anchor,i,j)
  let r : D ⊕ S → MvPolynomial (D ⊕ S) ℂ := Sum.elim
    (fun (v,i,j) => X (.inl (v,i,j)) - X (.inl (anchor,i,j)))
    (fun q => X (.inr q))
  let P' := bind₁ r P
  have he (f : D → ℂ) (s : S → ℂ) :
      eval (Sum.elim f s) P' = eval (Sum.elim (N f) s) P := by
    change eval₂Hom (RingHom.id ℂ) (Sum.elim f s) (bind₁ r P) = _
    rw [eval₂Hom_bind₁]
    change eval (fun q => eval (Sum.elim f s) (r q)) P = _
    have hv : (fun q => eval (Sum.elim f s) (r q)) = Sum.elim (N f) s := by
      funext q
      rcases q with ⟨v,i,j⟩ | q <;> simp [r,N]
    rw [hv]
  have hn₀ : N f₀ = f₀ := by
    funext q
    rcases q with ⟨v,i,j⟩
    change f₀ (v,i,j) - f₀ (anchor,i,j) = _
    rw [h₀,sub_zero]
  have hp' : P' ≠ 0 := by
    intro hz
    have h := he f₀ s₀
    rw [hz,map_zero,hn₀] at h
    exact hP h.symm
  obtain ⟨f,hSimple,hF⟩ := higher_t0_core_scalar_fibre1159 src dst diff offset P' hp'
  refine ⟨N f, fun i j => sub_self _,?_ ,?_⟩
  · intro g
    have hB : (higherEdgeAffineTable src dst offset g).map (eval (N f)) =
        (higherEdgeAffineTable src dst offset g).map (eval f) := by
      rw [higher_actual_edge_literal_readback,higher_actual_edge_literal_readback]
      ext i j
      change (f (dst g,i,j)-f (anchor,i,j)+offset (dst g) i j) -
          (f (src g,i,j)-f (anchor,i,j)+offset (src g) i j) =
        (f (dst g,i,j)+offset (dst g) i j) - (f (src g,i,j)+offset (src g) i j)
      abel
    rw [hB]
    exact hSimple g
  · intro hz
    apply hF
    let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
    apply MvPolynomial.funext
    intro s
    rw [higher_t0_whole_record_specialize,he,← higher_t0_whole_record_specialize,hz]

#print axioms higher_actual_anchored_fibre1159
end RectangularH3.LowDeficit
