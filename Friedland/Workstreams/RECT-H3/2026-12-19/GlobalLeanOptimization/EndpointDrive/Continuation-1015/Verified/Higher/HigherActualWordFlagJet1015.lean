import HigherLiteralBorderJet1015
import HigherActualCrossDoubleCost0941

namespace RectangularH3.LowDeficit
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal
open Module Matrix LinearMap
open scoped BigOperators
noncomputable section

section Border
variable {I J V : Type*} {D : I → Type*}
  [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V]
  [∀ i, AddCommGroup (D i)] [∀ i, Module ℂ (D i)]

/-- Every row retains the original selected pair velocity at i and
pairs it with the actual labelled conormal word at j. -/
def higherWordBorder1015 (L : ∀ i, D i →ₗ[ℂ] V) (F : J → Dual ℂ V) :
    (∀ i, D i) →ₗ[ℂ] (I × J → ℂ) :=
  LinearMap.pi fun q => (F q.2).comp ((L q.1).comp (LinearMap.proj q.1))

/-- The border is linear in the literal word; this is its actual
first derivative under any varying word with the same pair maps. -/
def higherWordBorderLinear1015 (L : ∀ i, D i →ₗ[ℂ] V) :
    (J → Dual ℂ V) →ₗ[ℂ] ((∀ i, D i) →ₗ[ℂ] (I × J → ℂ)) where
  toFun := higherWordBorder1015 L
  map_add' F G := by
    ext v q
    rfl
  map_smul' a F := by
    ext v q
    rfl

def higherWordProject1015 (L : ∀ i, D i →ₗ[ℂ] V) : (∀ i, D i) →ₗ[ℂ] V :=
  ∑ i, (L i).comp (LinearMap.proj i)

def higherWordCoeffLift1015 (c : J → ℂ) : (I × J → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : I, ∑ j : J, c j • LinearMap.proj (i,j)

theorem higher_word_coeff_on_literal_border1015 (L : ∀ i, D i →ₗ[ℂ] V)
    (F : J → Dual ℂ V) (c : J → ℂ) (v : ∀ i, D i) :
    (higherWordCoeffLift1015 c) (higherWordBorder1015 L F v) =
      (∑ j, c j • F j) (higherWordProject1015 L v) := by
  simp only [higherWordCoeffLift1015,higherWordBorder1015,higherWordProject1015,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.pi_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,map_sum,smul_eq_mul]

omit [Fintype J] in
/-- The literal border's annihilator is exactly the annihilator of
the union of physical pair velocities killed by the whole word. -/
theorem higher_word_border_annihilator_actual1015 (L : ∀ i, D i →ₗ[ℂ] V)
    (F : J → Dual ℂ V) (z : Dual ℂ V) :
    z ∈ ((LinearMap.ker (higherWordBorder1015 L F)).map
        (higherWordProject1015 L)).dualAnnihilator ↔
      ∀ i (v : D i), (∀ j, F j (L i v) = 0) → z (L i v) = 0 := by
  classical
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hz i v hv
    let w : ∀ i, D i := LinearMap.single ℂ D i v
    have hw : w ∈ LinearMap.ker (higherWordBorder1015 L F) := by
      apply LinearMap.mem_ker.mpr
      funext q
      rcases q with ⟨k,j⟩
      change F j (L k (w k)) = 0
      by_cases e : k = i
      · subst k
        simpa [w,LinearMap.single_apply] using hv j
      · simp [w,LinearMap.single_apply,e]
    have hx : higherWordProject1015 L w = L i v := by
      simp only [higherWordProject1015, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single i]
      · simp [w,LinearMap.single_apply]
      · intro k _ e
        simp [w,LinearMap.single_apply,e]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    have hh := hz _ (Submodule.mem_map_of_mem (f:=higherWordProject1015 L) hw)
    rwa [hx] at hh
  · intro hz _ hv
    obtain ⟨w,hw,rfl⟩ := hv
    simp only [higherWordProject1015, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply hz
    intro j
    exact congrFun (LinearMap.mem_ker.mp hw) (i,j)
end Border

/-- Use the same original radial quotient on every pair map. -/
def higherActualFixedPairProjection1015 {a b r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (i : Fin r) :
    ((Fin a → ℂ) × (Fin b → ℂ)) →ₗ[ℂ] (Pair a b ⧸ radialSpan x y) :=
  (radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))

/-- For actual pair maps in the one radial quotient and a true
labelled word derivative, construct the moving-Z first-order jet and
its actual compatibility with the support coefficients. The image
guards are the rank tangent conditions on the literal borders
M and (M;X), not an independently supplied Z derivative. -/
theorem higher_actual_word_flag_first_jet1015
    {a b r : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (F : Fin r → Dual ℂ (Pair a b ⧸ radialSpan x y))
    (dF : U →ₗ[ℂ] (Fin r → Dual ℂ (Pair a b ⧸ radialSpan x y)))
    (hM :
      let M := higherWordBorder1015 (higherActualFixedPairProjection1015 x y) F
      let dM := (higherWordBorderLinear1015 (higherActualFixedPairProjection1015 x y)).comp dF
      ∀ u v, v ∈ LinearMap.ker M → dM u v ∈ LinearMap.range M)
    (hMX :
      let L := higherActualFixedPairProjection1015 x y
      let M := higherWordBorder1015 L F
      let dM := (higherWordBorderLinear1015 L).comp dF
      let X := higherWordProject1015 L
      ∀ u v, v ∈ LinearMap.ker M → X v = 0 → (dM u v,0) ∈ LinearMap.range (M.prod X)) :
    let W := Pair a b ⧸ radialSpan x y
    let L := higherActualFixedPairProjection1015 x y
    let M := higherWordBorder1015 L F
    let X := higherWordProject1015 L
    let dM := (higherWordBorderLinear1015 L).comp dF
    let Z := ((LinearMap.ker M).map X).dualAnnihilator
    ∃ (Q : Z →ₗ[ℂ] Dual ℂ (Fin r × Fin r → ℂ))
      (dZ : U →ₗ[ℂ] (Z →ₗ[ℂ] (Dual ℂ W ⧸ Z))),
      (∀ z v, Q z (M v) = z.val (X v)) ∧
      (∀ u z, ∃ (z' : Dual ℂ W) (q' : Dual ℂ (Fin r × Fin r → ℂ)),
        dZ u z = Z.mkQ z' ∧ ∀ v, z' (X v) = Q z (dM u v) + q' (M v)) ∧
      ∀ u (c : Fin r → ℂ) (z : Z), (∑ j, c j • F j) = z.val →
        dZ u z = Z.mkQ (∑ j, c j • dF u j) := by
  classical
  dsimp only
  let L := higherActualFixedPairProjection1015 x y
  let M := higherWordBorder1015 L F
  let X := higherWordProject1015 L
  let dM := (higherWordBorderLinear1015 L).comp dF
  obtain ⟨Q,dZ,hQ,hJet,hUnique⟩ := higher_literal_border_first_jet1015 M X dM hM hMX
  refine ⟨Q,dZ,hQ,hJet,?_⟩
  intro u c z hz
  apply hUnique u z (higherWordCoeffLift1015 c)
  · intro v
    change higherWordCoeffLift1015 c (higherWordBorder1015 L F v) = z.val (X v)
    rw [higher_word_coeff_on_literal_border1015,hz]
  · intro v _
    change (∑ j, c j • dF u j) (higherWordProject1015 L v) =
      higherWordCoeffLift1015 c (higherWordBorder1015 L (dF u) v)
    rw [higher_word_coeff_on_literal_border1015]

#print axioms higher_word_border_annihilator_actual1015
#print axioms higher_actual_word_flag_first_jet1015
end
end RectangularH3.LowDeficit
