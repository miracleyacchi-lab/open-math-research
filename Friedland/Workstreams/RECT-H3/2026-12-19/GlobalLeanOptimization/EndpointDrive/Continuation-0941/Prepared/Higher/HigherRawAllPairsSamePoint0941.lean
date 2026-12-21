import HigherActualTwoMarkOpen0848
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Pi

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open Matrix MvPolynomial
open scoped BigOperators

abbrev HigherPairRawVariables (a b r : ℕ) := (Fin r × Fin a) ⊕ (Fin r × Fin b)

/-- Simultaneous renaming of the first and second original factor labels. -/
def higherRawLabelPerm {a b r : ℕ} (π : Equiv.Perm (Fin r)) :
    Equiv.Perm (HigherPairRawVariables a b r) :=
  Equiv.sumCongr (Equiv.prodCongr π (Equiv.refl _)) (Equiv.prodCongr π (Equiv.refl _))

/-- Radial rows permute with the labels. Both actual pair derivative
arms retain their physical coordinates and Bool tags. -/
def higherRawTwoMarkRowPerm {a b r : ℕ} (π : Equiv.Perm (Fin r)) :
    Equiv.Perm (Bool × MarkPairArm a b r) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr π (Equiv.refl _))

theorem higher_raw_two_mark_relabel_matrix0941 {K : Type*} [CommRing K] {a b r : ℕ}
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (s t : Bool → Fin r)
    (π : Equiv.Perm (Fin r)) (hπ : ∀ i, π (s i) = t i) :
    higherRawTwoMark (x ∘ π) (y ∘ π) s =
      (higherRawTwoMark x y t).submatrix (higherRawTwoMarkRowPerm π) id := by
  ext l ij
  rcases l with ⟨i,j|u|v⟩
  · rfl
  · change (if ij.1 = u then y (π (s i)) ij.2 else 0) =
      (if ij.1 = u then y (t i) ij.2 else 0)
    rw [hπ]
  · change (if ij.2 = v then x (π (s i)) ij.1 else 0) =
      (if ij.2 = v then x (t i) ij.1 else 0)
    rw [hπ]

/-- The quotient is literally by the same radial submodule, not a new
set of freely chosen radial vectors. -/
theorem higher_raw_relabel_radial_span0941 {a b r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (π : Equiv.Perm (Fin r)) :
    radialSpan (x ∘ π) (y ∘ π) = radialSpan x y := by
  unfold radialSpan
  apply congrArg (Submodule.span ℂ)
  ext u
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨π i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨π.symm i,by simp⟩

/-- Full raw two-mark rank is transported by the radial-row
permutation alone. No replacement of a tangent direction is used. -/
theorem higher_raw_two_mark_relabel_injective0941 {K : Type*} [CommRing K] {a b r : ℕ}
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (s t : Bool → Fin r)
    (π : Equiv.Perm (Fin r)) (hπ : ∀ i, π (s i) = t i)
    (hs : Function.Injective (higherRawTwoMark (x ∘ π) (y ∘ π) s).mulVec) :
    Function.Injective (higherRawTwoMark x y t).mulVec := by
  rw [higher_raw_two_mark_relabel_matrix0941 x y s t π hπ] at hs
  intro u v hu
  apply hs
  funext j
  exact congrFun hu (higherRawTwoMarkRowPerm π j)

/-- One nonzero condition in the original x/y variables works for
every ordered pair of distinct raw labels simultaneously. In particular
any two selected labels use the same x/y and hence the same quotient. -/
theorem higher_raw_all_pairs_same_point0941
    {a b r E : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hroom : 2+(a-2)*(b-2) ≤ r) (hrE : r+E=a*b) :
    ∃ G : MvPolynomial (HigherPairRawVariables a b r) ℂ, G ≠ 0 ∧
      ∀ v : HigherPairRawVariables a b r → ℂ, eval v G ≠ 0 →
        ∀ s : Bool ↪ Fin r, Function.Injective (higherRawTwoMark
          (fun i j => v (.inl (i,j))) (fun i j => v (.inr (i,j))) s).mulVec := by
  classical
  obtain ⟨s0,Q,hQ,ho⟩ := higher_two_mark_open_on_raw_pairs ha hb hroom hrE
  choose π hπ using fun s : Bool ↪ Fin r =>
    Equiv.Perm.exists_extending_pair s0 s s0.injective s.injective
  let F (s : Bool ↪ Fin r) : MvPolynomial (HigherPairRawVariables a b r) ℂ :=
    rename (higherRawLabelPerm (a:=a) (b:=b) (π s)) Q
  have hF (s : Bool ↪ Fin r) : F s ≠ 0 := by
    intro h
    apply hQ
    apply rename_injective (higherRawLabelPerm (a:=a) (b:=b) (π s))
      (higherRawLabelPerm (a:=a) (b:=b) (π s)).injective
    simpa only [F,map_zero] using h
  let G := ∏ s : Bool ↪ Fin r, F s
  refine ⟨G,Finset.prod_ne_zero_iff.mpr (fun s _ => hF s),?_⟩
  intro v hv s
  have he : (∏ p : Bool ↪ Fin r, eval v (F p)) ≠ 0 := by
    simpa only [G,map_prod] using hv
  have hp : eval v (F s) ≠ 0 := (Finset.prod_ne_zero_iff.mp he) s (Finset.mem_univ _)
  change eval v (rename (higherRawLabelPerm (a:=a) (b:=b) (π s)) Q) ≠ 0 at hp
  rw [MvPolynomial.eval_rename] at hp
  let x : Fin r → Fin a → ℂ := fun i j => v (.inl (i,j))
  let y : Fin r → Fin b → ℂ := fun i j => v (.inr (i,j))
  change Function.Injective (higherRawTwoMark x y s).mulVec
  apply higher_raw_two_mark_relabel_injective0941 x y s0 s (π s) (hπ s)
  exact ho (v ∘ higherRawLabelPerm (a:=a) (b:=b) (π s)) hp

#print axioms higher_raw_two_mark_relabel_matrix0941
#print axioms higher_raw_relabel_radial_span0941
#print axioms higher_raw_two_mark_relabel_injective0941
#print axioms higher_raw_all_pairs_same_point0941
end RectangularH3.LowDeficit
