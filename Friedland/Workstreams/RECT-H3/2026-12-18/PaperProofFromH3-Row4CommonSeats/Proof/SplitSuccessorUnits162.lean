import SplitCoordinateCharts161
import Mathlib.Logic.Equiv.Fintype

namespace RectangularH3.SmallWide.Split162
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split161
noncomputable section

variable {b s t : ℕ}

/-- If the complementary coordinates of the two quotients are disjoint,
selected ordinary completion marks can belong to the successor head.
Permute its physical head rows, leaving its annihilator unchanged. -/
theorem place_successor_units {J : Type*} [Finite J]
    (E : Fin s ⊕ Fin (b-s) ≃ Fin b) (D : Fin t ⊕ Fin (b-t) ≃ Fin b)
    (disj : ∀ i j, outPart E i ≠ outPart D j)
    (raw : J ↪ Fin s) (seat : J ↪ Fin (b-t)) :
    ∃ U : Matrix (Fin s) (Fin b) ℂ,
      QuotientSplit U (literalHeadQuotient E (coordHead E)) ∧
      ∀ i, vecMul (U (raw i)) (literalHeadQuotient D (coordHead D))=axis (seat i) := by
  classical
  have hs (j : J) : ∃ i : Fin s, E (.inl i)=outPart D (seat j) := by
    obtain ⟨u,hu⟩ := E.surjective (outPart D (seat j))
    cases u with
    | inl i => exact ⟨i,hu⟩
    | inr i => exact False.elim (disj i (seat j) hu)
  choose fn hfn using hs
  have hi : Function.Injective fn := by
    intro i j h
    apply seat.injective
    apply (outPart D).injective
    rw [← hfn i,← hfn j,h]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair raw fn raw.injective hi
  let U : Matrix (Fin s) (Fin b) ℂ := (coordHead E).submatrix p id
  let H := literalHeadQuotient E (coordHead E)
  have hk : U*H=0 := by
    ext i j
    exact congrFun (congrFun (literalHeadQuotient_killed E (coordHead E)) (p i)) j
  have hu : Function.Surjective U.mulVec := by
    intro v
    have hdet : (pivotBlock E (coordHead E)).det≠0 := by
      rw [coordHead_pivot,Matrix.det_one]; exact one_ne_zero
    obtain ⟨x,hx⟩ := pivot_surjective E (coordHead E) hdet (v ∘ p.symm)
    refine ⟨x,funext fun i => ?_⟩
    change (coordHead E).mulVec x (p i) = v i
    simpa only [Function.comp_apply,p.symm_apply_apply] using congrFun hx (p i)
  have hf : Function.Injective H.mulVec := by
    obtain ⟨L,hL⟩ := (literalHeadQuotient_split E (coordHead E)
      (by rw [coordHead_pivot,Matrix.det_one]; exact one_ne_zero)).lifted
    intro x y hxy
    have he (x : Fin (b-s) → ℂ) : L.mulVec (H.mulVec x)=x := by
      rw [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
    rw [← he x,← he y,hxy]
  refine ⟨U,quotientSplit_of_annihilator U H hk hu hf,?_⟩
  intro j
  rw [coordHead_read]
  funext i
  change axis (E (.inl (p (raw j)))) (outPart D i)=axis (seat j) i
  rw [hp,hfn]
  simp [axis,(outPart D).injective.eq_iff]

#print axioms place_successor_units
end
end RectangularH3.SmallWide.Split162
