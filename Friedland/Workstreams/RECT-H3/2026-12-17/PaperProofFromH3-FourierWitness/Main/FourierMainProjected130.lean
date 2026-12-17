import FourierPhysicalBaseline130
import MainColumnZero129

/-! The actual off-owner main-width arm and added radial relation, after
the quotient by the literal baseline. No arbitrary chart rank is used. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129
noncomputable section

variable {O Tail : Type*} [Fintype O] [DecidableEq O] [AddCommGroup Tail] [Module ℂ Tail]
  {p q : ℕ}

def mainW : MainSpace O Tail := (conicInfinity,0,0)

/-- Entrywise expansion of the raw second-arm/radial combination. The
code of a base/ordinary owner is a coordinate axis, so its a,j block
uses just the coefficient at a. Extras carry genuine Fourier codes. -/
def actualMainSum (xi : ℂ) (w : Fin p → ℂ) (v : O → Fin p → ℂ)
    (β γ rad : Fin q → Fin p → ℂ) (δ : O → Fin q → Fin p → ℂ) :
    Fin p → Fin q → MainSpace O Tail :=
  fun a j =>
    β j a • mainB (xi^a.val) + (∑ k, (γ j k*charAt xi k a) • mainA (w k)) +
      (∑ o, δ o j a • embedOrdinary o (v o a)) + rad j a • mainW

theorem main_sum_projected (xi zeta u : ℂ) (w : Fin p → ℂ) (v : O → Fin p → ℂ)
    (lam η : Fin q → ℂ) (μ : Fin q → O → ℂ)
    (β γ rad : Fin q → Fin p → ℂ) (δ : O → Fin q → Fin p → ℂ)
    (a : Fin p) (j : Fin q) :
    ((columnwise (fun j =>
      assembledColumn (Tail := Tail) (lam j) (η j) (u*zeta^j.val) (μ j))
      (actualMainSum xi w v β γ rad δ)) a j).1 =
      physicalColumn (lam j) (η j) (u*zeta^j.val) (fun a => xi^a.val)
        (β j) w (γ j) (charAt xi) (rad j) a := by
  let f : (Fin 5 → ℂ) →ₗ[ℂ] ℂ × ℂ := columnMap (lam j) (η j) (u*zeta^j.val)
  let Q : MainSpace O Tail →ₗ[ℂ] ℂ × ℂ :=
    f.comp (LinearMap.fst ℂ _ _)
  change Q (actualMainSum (Tail := Tail) xi w v β γ rad δ a j) = _
  have hB (t : ℂ) : Q (mainB t) = f (conicB t) := rfl
  have hA (t : ℂ) : Q (mainA t) = f (conicA t) := rfl
  have hOrd (o : O) (t : ℂ) : Q (embedOrdinary o t) = 0 := f.map_zero
  have hW : Q mainW = f conicInfinity := rfl
  simp only [actualMainSum,map_add,map_sum,map_smul,hB,hA,hOrd,hW,smul_zero,
    Finset.sum_const_zero,add_zero]
  have hBase (g : Fin p → ℂ) :
      (∑ k, β j k*g k*(if k=a then 1 else 0)) = β j a*g a := by
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hExtra (g : Fin p → ℂ) :
      (∑ k, (γ j k*charAt xi k a)*g k) =
      ∑ k, γ j k*g k*charAt xi k a := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hs₁ (c : ℂ) (y : ℂ × ℂ) : (c • y).1 = c*y.1 := rfl
  have hs₂ (c : ℂ) (y : ℂ × ℂ) : (c • y).2 = c*y.2 := rfl
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, hs₁, physicalColumn,hBase,hExtra]
    rw [mul_comm (rad j a)]
  · simp only [Prod.snd_add, Prod.snd_sum, hs₂, physicalColumn,hBase,hExtra]
    rw [mul_comm (rad j a)]

theorem ordinary_sum_projected (xi zeta u : ℂ) (w : Fin p → ℂ) (v : O → Fin p → ℂ)
    (lam η : Fin q → ℂ) (μ : Fin q → O → ℂ)
    (β γ rad : Fin q → Fin p → ℂ) (δ : O → Fin q → Fin p → ℂ)
    (a : Fin p) (j : Fin q) (o : O) :
    ((columnwise (fun j =>
      assembledColumn (Tail := Tail) (lam j) (η j) (u*zeta^j.val) (μ j))
      (actualMainSum xi w v β γ rad δ)) a j).2 o =
      δ o j a*(v o a-μ j o) := by
  let Q : MainSpace O Tail →ₗ[ℂ] ℂ :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : O => ℂ) o).comp
      ((LinearMap.snd ℂ (ℂ × ℂ) (O → ℂ)).comp
        (assembledColumn (Tail := Tail) (lam j) (η j) (u*zeta^j.val) (μ j)))
  change Q (actualMainSum (Tail := Tail) xi w v β γ rad δ a j) = _
  have hB (t : ℂ) : Q (mainB t) = 0 := (ordinaryEval (μ j o)).map_zero
  have hA (t : ℂ) : Q (mainA t) = 0 := (ordinaryEval (μ j o)).map_zero
  have hW : Q mainW = 0 := (ordinaryEval (μ j o)).map_zero
  have hOrd (k : O) (t : ℂ) :
      Q (embedOrdinary k t) = if k = o then t-μ j o else 0 := by
    change ordinaryEval (μ j o) (if o=k then ordinaryMark t else 0) = _
    by_cases h : k = o
    · subst k
      simp [ordinary_eval_mark]
    · have hne : o ≠ k := fun e => h e.symm
      simp [h,hne]
  simp only [actualMainSum,map_add,map_sum,map_smul,hB,hA,hW,hOrd,
    Finset.sum_const_zero,zero_add,add_zero,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- MF7/MF8 on the actual raw relation. The baseline may be any vector
of the actual kernel; MF6 expresses it as the literal baseline span.
The masks assert that own slots have no included arm. The eta/lambda
and root inputs are exactly the checked MainColumnZero hypotheses. -/
theorem raw_main_relation_zero [NeZero p] [NeZero q] {s d : ℕ}
    {xi zeta u : ℂ} (hx : xi^p=1) (hz : zeta^q=1)
    (hxi : Function.Injective (fun a : Fin p => xi^a.val))
    (hzeta : Function.Injective (fun j : Fin q => zeta^j.val))
    (hs : s ≤ p) (hd : d ≤ q) (hbudget : s*q+d*p ≤ p*q)
    (hu : u ≠ 0) (hun : ‖u‖ ≤ (1/2:ℝ))
    (lam η : Fin q → ℂ) (μ : Fin q → O → ℂ)
    (w : Fin p → ℂ) (v : O → Fin p → ℂ)
    (hw : ∀ k ∈ marked129 p s, w k ≠ 0 ∧ w k ≠ 1 ∧ ‖u*w k/(w k-1)‖ ≤ (1/2:ℝ))
    (β γ rad : Fin q → Fin p → ℂ) (δ : O → Fin q → Fin p → ℂ) (x : Fin p → Fin q → ℂ)
    (hlam : ∀ j, lam j ≠ 0) (hη : ∀ j, η j ≠ 1)
    (hpiv : ∀ (a : Fin p) (j : Fin q), pivot xi zeta u a j ≠ 0)
    (hβowner : ∀ (j : Fin q) (a : Fin p), xi^a.val=lam j → β j a=0)
    (hγowner : ∀ j k, w k=η j → γ j k=0)
    (hδowner : ∀ o j a, v o a=μ j o → δ o j a=0)
    (hmask : ∀ k, k ∉ marked129 p s → ∀ j, γ j k=0)
    (hrad : ∀ a j, rad j a=∑ i ∈ marked129 q d, charAt zeta i j*x a i)
    (B : Fin p → Fin q → MainSpace O Tail)
    (hB : columnwise (fun j =>
      assembledColumn (lam j) (η j) (u*zeta^j.val) (μ j)) B = 0)
    (hRaw : B+actualMainSum xi w v β γ rad δ=0) :
    β=0 ∧ γ=0 ∧ δ=0 ∧ rad=0 ∧ ∀ a i, i ∈ marked129 q d → x a i=0 := by
  let P : (Fin p → Fin q → MainSpace O Tail) →ₗ[ℂ] (Fin p → Fin q → Target O) :=
    columnwise (fun j => assembledColumn (lam j) (η j) (u*zeta^j.val) (μ j))
  have hproj : P (actualMainSum xi w v β γ rad δ)=0 := by
    have h := congrArg P hRaw
    change P B=0 at hB
    simpa only [map_add, map_zero, hB, zero_add] using h
  have hm (j : Fin q) (a : Fin p) :
      physicalColumn (lam j) (η j) (u*zeta^j.val) (fun a => xi^a.val)
        (β j) w (γ j) (charAt xi) (rad j) a=(0,0) := by
    have hh := congrArg (fun z => (z a j).1) hproj
    exact (main_sum_projected (Tail := Tail) xi zeta u w v lam η μ β γ rad δ a j).symm.trans hh
  have hδ : δ=0 := by
    funext o j a
    have hh := congrArg (fun z => (z a j).2 o) hproj
    have hz' : δ o j a*(v o a-μ j o)=0 :=
      (ordinary_sum_projected (Tail := Tail) xi zeta u w v lam η μ β γ rad δ a j o).symm.trans hh
    rcases mul_eq_zero.mp hz' with h | h
    · exact h
    · exact hδowner o j a (sub_eq_zero.mp h)
  obtain ⟨hβ,hγ,hr,hx'⟩ :=
    main_columns_zero hx hz hxi hzeta hs hd hbudget hu hun lam η w hw β γ rad x
      hlam hη hpiv hβowner hγowner hmask hrad hm
  exact ⟨hβ,hγ,hδ,hr,hx'⟩

#print axioms main_sum_projected
#print axioms ordinary_sum_projected
#print axioms raw_main_relation_zero
end
end RectangularH3.FortyEight.Fourier.Main
