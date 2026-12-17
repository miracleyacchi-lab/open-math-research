import ShortGenuineIndependent131
import FourierPhysicalRoster131

/-! Realize the checked short-width family in the literal local Jacobian.
The first-space map is just a coordinate chart; the proof does not assume
genericity or any additional rank claim. -/
namespace RectangularH3.FortyEight.FourierShort
open scoped BigOperators
open RectangularH3.FortyEight.Fourier.Main
open RectangularH3.FortyEight.Mixed
open RectangularH3.FortyEight.Mixed.Fourier129
open Matrix MvPolynomial
noncomputable section

variable {p q s d n k a r c : ℕ} {Tail : Type*} [AddCommGroup Tail] [Module ℂ Tail]

def physicalChart (T : SqSpace n Tail ≃ₗ[ℂ] (Fin a → ℂ)) :
    (Fin p → Fin q → SqSpace n Tail) →ₗ[ℂ] Physical a q p where
  toFun v i j := T (v i j)
  map_add' v w := by funext i j; exact T.map_add _ _
  map_smul' z v := by funext i j; exact T.map_smul _ _

theorem physicalChart_injective (T : SqSpace n Tail ≃ₗ[ℂ] (Fin a → ℂ)) :
    Function.Injective (physicalChart (p := p) (q := q) T) := by
  intro v w h
  funext i j
  exact T.injective (congrFun (congrFun h i) j)

variable {ι : Type*} [DecidableEq ι]
variable {owner : Fin r → ι} {slice : Fin c → ι} {t : ι}

set_option maxHeartbeats 250000 in
theorem short_local_witness_from_genuine (sliceOrder : Fin p ≃ Slices slice t)
    (col : ShortOwner p s n → Fin q)
    (pre : ShortOwner p s n ↪ Fin q × Fin k)
    (use : Labels owner t ↪ ShortOwner p s n)
    (xi zeta dummy : ℂ) (alpha : Fin n → Fin p → ℂ) (wts : Fin p → ℂ)
    (base : Fin q → Fin k → SqSpace n Tail)
    (T : SqSpace n Tail ≃ₗ[ℂ] (Fin a → ℂ))
    (hpre : ∀ o, (pre o).1 = col o)
    (hx : ∀ o, base (pre o).1 (pre o).2 = shortOwnerX xi dummy alpha wts o)
    (hq : 0 < q) (hlo : Fintype.card (ShortOwner p s n) ≤ r)
    (hhi : r ≤ Fintype.card (Fin q × Fin k) + Fintype.card (Freq q d))
    (hind : LinearIndependent ℂ (shortGenuine (d := d) xi zeta dummy alpha wts col base)) :
    ∃ h : Fin r → Fin q, ∃ z : Raw r a q c,
      Function.Injective ((literalBatchV owner slice t h).map
        (eval (supported owner slice z))).mulVec ∧
      (∀ i : Labels owner t, yAt z i.val = basisSecond (h i.val)) := by
  classical
  let x : ShortRadial q k d → Fin a → ℂ := fun i => T (shortPairX base i)
  let y : ShortRadial q k d → Fin q → ℂ := shortPairY zeta
  have hy (o : ShortOwner p s n) : y (.inl (pre o)) = basisSecond (col o) := by
    change Pi.single (pre o).1 1 = _
    exact congrArg (fun j => Pi.single (M := fun _ : Fin q => ℂ) j 1) (hpre o)
  let eqArm : {p : ShortOwner p s n × Fin q // p.2 ≠ col p.1} ≃ ShortArm col :=
    Equiv.subtypeProdEquivSigmaSubtype (fun (o : ShortOwner p s n) (j : Fin q) => j ≠ col o)
  have hc : LinearIndependent ℂ (physicalChart T ∘ shortGenuine (d := d) xi zeta dummy alpha wts col base) :=
    hind.map' (physicalChart T) (LinearMap.ker_eq_bot.mpr (physicalChart_injective T))
  have heq :
    Sum.elim (literalCarry (e := p) x y)
      (fun p : {p : ShortOwner p s n × Fin q // p.2 ≠ col p.1} =>
        literalArm (fun o => x (.inl (pre o))) (shortOwnerCode xi) p.val) =
    (physicalChart T ∘ shortGenuine (d := d) xi zeta dummy alpha wts col base) ∘
      Equiv.sumCongr (Equiv.refl _) eqArm := by
    funext idx i j
    cases idx with
    | inl p =>
      obtain ⟨l,o⟩ := p
      change literalCarry x y (l,o) i j =
        T ((Pi.single (M := fun _ : Fin p => ℂ) l 1 i * y o j) • shortPairX base o)
      rw [T.map_smul]
      by_cases h : l=i
      · subst l
        simp [literalCarry,x]
        rfl
      · simp [literalCarry,h]
    | inr p =>
      obtain ⟨⟨o,l⟩,h⟩ := p
      change shortOwnerCode xi o i • radial (x (.inl (pre o))) (basisSecond l) j =
        T ((shortOwnerCode xi o i * Pi.single (M := fun _ : Fin q => ℂ) l 1 j) • shortOwnerX xi dummy alpha wts o)
      rw [T.map_smul,show x (.inl (pre o)) = T (shortOwnerX xi dummy alpha wts o) from congrArg T (hx o)]
      funext u
      simp only [radial,Pi.smul_apply,smul_eq_mul,basisSecond]
      ring
  exact local_witness_of_physical_roster sliceOrder pre use col hq hlo hhi x y (shortOwnerCode xi)
    hy (by rw [heq]; exact hc.comp _ (Equiv.injective _))

#print axioms short_local_witness_from_genuine
end
end RectangularH3.FortyEight.FourierShort
