import FourPencilBaseActual1302
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix
noncomputable section

/-- Relabel the V24 original power/extra roster to the paper's n labels.
The physical 2×B coordinates, P, slopes, and kernel vectors stay fixed. -/
theorem generic_pencil_real_pair_frame1302 {b k : ℕ} (h : k<b) :
    Contact.Generic (fun z : PCoords1302 b k→ℂ =>
      ∃ t : Fin (2*b-k)→ℂ, ∃ y : Fin (2*b-k)→Fin b→ℂ,
        Function.Injective t ∧ Function.Surjective (rawP1302 z).mulVec ∧
        Function.Injective (pairMatrix1302 t y).mulVec ∧
        LinearMap.range (pairMatrix1302 t y).mulVecLin=
          LinearMap.ker (rawP1302 z).mulVecLin) := by
  classical
  apply (generic_pencil_real_pair_frame_roster1302 h).mono
  intro z hz
  obtain ⟨Y,ht,hP,hM,hK⟩:=hz
  have hcard : Fintype.card (Fin (2*b-k))=Fintype.card (PencilRoster1302 b k) := by
    simp [Fintype.card_sum,Fintype.card_prod]
    omega
  let e : Fin (2*b-k)≃PencilRoster1302 b k := Fintype.equivOfCardEq hcard
  let t : Fin (2*b-k)→ℂ := pencilSlope1302 ∘ e
  let y : Fin (2*b-k)→Fin b→ℂ := Y ∘ e
  let M := pairMatrix1302 pencilSlope1302 Y
  have hmat : pairMatrix1302 t y=M.submatrix id e := rfl
  have hmul (v : Fin (2*b-k)→ℂ) :
      pairMatrix1302 t y *ᵥ v = M *ᵥ (v ∘ e.symm) := by
    rw [hmat]
    exact Matrix.submatrix_mulVec_equiv M v id e
  have hinj : Function.Injective (pairMatrix1302 t y).mulVec := by
    intro u v he
    rw [hmul,hmul] at he
    have hh := hM he
    funext i
    have h := congrFun hh (e i)
    simpa using h
  have hrange : LinearMap.range (pairMatrix1302 t y).mulVecLin=
      LinearMap.range M.mulVecLin := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v ∘ e.symm,(hmul v).symm⟩
    · rintro ⟨v,rfl⟩
      refine ⟨v ∘ e,?_⟩
      change pairMatrix1302 t y *ᵥ (v ∘ e)=M*ᵥv
      rw [hmul]
      congr 1
      funext i
      simp
  exact ⟨t,y,ht.comp e.injective,hP,hinj,hrange.trans hK⟩

#print axioms generic_pencil_real_pair_frame1302
end
end RectangularH3.Four.V24
