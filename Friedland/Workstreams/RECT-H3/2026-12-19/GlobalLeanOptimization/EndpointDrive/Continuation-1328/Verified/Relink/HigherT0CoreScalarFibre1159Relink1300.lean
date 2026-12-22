import HigherActualT0WholeRecordObstructionRelink1300
import HigherActualEdgeAffineTableRelink1300

namespace RectangularH3.LowDeficit
open MvPolynomial RectangularH3.Contact

/-- In the actual block-difference chart for HIGHER §3 at t=0, a
nonzero joint obstruction cannot become identically zero in the scalar
variables on the entire simple-spectrum locus. This takes the edge
guard from the actual polynomial differences, not from a new assumed
genericity condition. The scalar specialization is the precise one
consumed by the fixed-core slot prescription. -/
theorem higher_t0_core_scalar_fibre1159
    {G I V Scalar : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (src dst : G → V) (diff : ∀ g, dst g ≠ src g) (offset : V → Matrix I I ℂ)
    (P : MvPolynomial ((V × I × I) ⊕ Scalar) ℂ) (hP : P ≠ 0) :
    ∃ f : V × I × I → ℂ,
      (∀ g, (((higherEdgeAffineTable src dst offset g).map (eval f)).charpoly).Separable) ∧
      bind₁ (Sum.elim (fun i => C (f i)) X) P ≠ (0 : MvPolynomial Scalar ℂ) := by
  let Core := V × I × I
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨v,hv⟩ := (show Generic (fun v : Core ⊕ Scalar → ℂ => eval v P ≠ 0) from
    ⟨P,hP,fun _ h => h⟩).nonempty
  let s : Scalar → ℂ := v ∘ Sum.inr
  let R : MvPolynomial Core ℂ := bind₁ (Sum.elim X (fun j => C (s j))) P
  have hR (f : Core → ℂ) : eval f R = eval (Sum.elim f s) P := by
    change eval₂Hom (RingHom.id ℂ) f (bind₁ (Sum.elim X (fun j => C (s j))) P) = _
    rw [eval₂Hom_bind₁]
    change eval (fun q => eval f (Sum.elim X (fun j => C (s j)) q)) P = _
    have he : (fun q => eval f (Sum.elim X (fun j => C (s j)) q)) = Sum.elim f s := by
      funext q
      cases q <;> simp
    rw [he]
  have hr : R ≠ 0 := by
    intro h
    have he : Sum.elim (v ∘ Sum.inl) s = v := by
      funext q
      cases q <;> rfl
    have hz := hR (v ∘ Sum.inl)
    rw [h,map_zero,he] at hz
    exact hv hz.symm
  obtain ⟨f,hSimple,hRf⟩ := ((higher_actual_affine_edge_open src dst diff offset).and
    (show Generic (fun f : Core → ℂ => eval f R ≠ 0) from ⟨R,hr,fun _ h => h⟩)).nonempty
  refine ⟨f,hSimple,fun hz => hRf ?_⟩
  rw [hR, ← higher_t0_whole_record_specialize f s P, hz, map_zero]

#print axioms higher_t0_core_scalar_fibre1159
end RectangularH3.LowDeficit
