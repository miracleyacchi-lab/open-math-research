import FourierMainSite131
import FourierMainIndependent131
import FourierPhysicalRoster131

/-! Put the genuine nonintegral main columns in the exact literal rawJac
orientation. The single first-coordinate chart is used on every site. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open RectangularH3.FortyEight.Mixed RectangularH3.FortyEight.Mixed.Fourier129
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129 RectangularH3.Fourier130
noncomputable section

variable {O Tail : Type*} [Fintype O] [DecidableEq O] [AddCommGroup Tail] [Module ℂ Tail]
    {p b n s d a : ℕ}

abbrev MainCarry (b n d : ℕ) := (Fin b × Fin n) ⊕ MainMarked b d

def mainCarryFirst {π : Fin b → MainSpace O Tail →ₗ[ℂ] Target O}
    (B : ∀ j, Module.Basis (Fin n) ℂ (LinearMap.ker (π j))) :
    MainCarry b n d → MainSpace O Tail
  | .inl (j,l) => B j l
  | .inr _ => mainW

def mainCarrySecond (zeta : ℂ) : MainCarry b n d → Fin b → ℂ
  | .inl (j,_) => basisSecond j
  | .inr k => charAt zeta k.val

def mainInputEquiv (col : MainOwner O p s → Fin b) :
    (Fin p × MainCarry b n d) ⊕ {u : MainOwner O p s × Fin b // u.2 ≠ col u.1} ≃
      MainIndex col n d :=
  (Equiv.sumCongr (Equiv.prodSumDistrib _ _ _)
    (Equiv.subtypeProdEquivSigmaSubtype (fun t j => j ≠ col t))).trans
    ((Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr
        ((Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaEquivProd _ _).symm).trans
          (Equiv.sigmaEquivProd _ _).symm)
        (Equiv.refl _)))

def mainReadout (chart : MainSpace O Tail ≃ₗ[ℂ] (Fin a → ℂ)) :
    (Fin p → Fin b → MainSpace O Tail) →ₗ[ℂ] Physical a b p where
  toFun x k j := chart (x k j)
  map_add' x y := by
    funext k j
    exact chart.map_add _ _
  map_smul' c x := by
    funext k j
    exact chart.map_smul _ _

omit [Fintype O] [DecidableEq O] in
theorem mainReadout_injective (chart : MainSpace O Tail ≃ₗ[ℂ] (Fin a → ℂ)) :
    Function.Injective (mainReadout (p := p) (b := b) chart) := by
  intro x y h
  funext k j
  exact chart.injective (congrFun (congrFun h k) j)

omit [Fintype O] [DecidableEq O] in
theorem mainReadout_carry (chart : MainSpace O Tail ≃ₗ[ℂ] (Fin a → ℂ))
    (k : Fin p) (x : MainSpace O Tail) (y : Fin b → ℂ) :
    mainReadout chart (rawCodedProduct (Pi.single k 1) x y) =
      literalCarry (fun _ : Unit => chart x) (fun _ => y) (k,()) := by
  funext i j l
  change (chart (((Pi.single k (1:ℂ) : Fin p → ℂ) i * y j) • x)) l =
    (if k = i then radial (chart x) y else 0) j l
  by_cases h : k = i
  · subst i
    simp [radial]
  · simp [h]

omit [Fintype O] [DecidableEq O] in
theorem mainReadout_arm (chart : MainSpace O Tail ≃ₗ[ℂ] (Fin a → ℂ))
    (z : Fin p → ℂ) (x : MainSpace O Tail) (j : Fin b) :
    mainReadout chart (rawCodedProduct z x (basisSecond j)) =
      literalArm (fun _ : Unit => chart x) (fun _ => z) ((),j) := by
  funext i k l
  change (chart ((z i * basisSecond j k) • x)) l =
    (z i • radial (chart x) (basisSecond j) k) l
  simp [radial, mul_assoc]

omit [Fintype O] in
theorem main_readout_independent {π : Fin b → MainSpace O Tail →ₗ[ℂ] Target O}
    (B : ∀ j, Module.Basis (Fin n) ℂ (LinearMap.ker (π j)))
    (chart : MainSpace O Tail ≃ₗ[ℂ] (Fin a → ℂ))
    (col : MainOwner O p s → Fin b) (pre : MainOwner O p s ↪ Fin b × Fin n)
    (xi zeta : ℂ) (w : Fin p → ℂ) (v : O → Fin p → ℂ)
    (hmark : ∀ t, mainCarryFirst (d := d) B (.inl (pre t)) = mainOwnerMark xi w v t)
    (hLI : LinearIndependent ℂ (mainPhysicalColumns (d := d) B col xi zeta w v)) :
    let x : MainCarry b n d → Fin a → ℂ := chart ∘ mainCarryFirst B
    let y : MainCarry b n d → Fin b → ℂ := mainCarrySecond zeta
    LinearIndependent ℂ (Sum.elim (literalCarry x y)
      (fun u : {u : MainOwner O p s × Fin b // u.2 ≠ col u.1} =>
        literalArm (fun i => x (.inl (pre i))) (mainOwnerCode xi) u.val)) := by
  dsimp only
  have h := (hLI.map' (mainReadout chart) (LinearMap.ker_eq_bot.mpr (mainReadout_injective chart))).comp
    (mainInputEquiv col) (Equiv.injective _)
  have he :
      (Sum.elim (literalCarry (chart ∘ mainCarryFirst (d := d) B) (mainCarrySecond zeta))
        (fun u : {u : MainOwner O p s × Fin b // u.2 ≠ col u.1} =>
          literalArm (fun i => chart (mainCarryFirst (d := d) B (.inl (pre i)))) (mainOwnerCode xi) u.val)) =
      (mainReadout chart ∘ mainPhysicalColumns B col xi zeta w v) ∘ mainInputEquiv col := by
    funext u
    rcases u with (⟨k,⟨j,l⟩ | f⟩ | ⟨⟨t,j⟩,hj⟩)
    · change literalCarry (chart ∘ mainCarryFirst B) (mainCarrySecond zeta)
        (k,.inl (j,l)) = mainReadout chart (baselineOfBases B ⟨k,j,l⟩)
      unfold baselineOfBases
      rw [codedBaseline_actual,mainReadout_carry]
      rfl
    · change literalCarry (chart ∘ mainCarryFirst B) (mainCarrySecond zeta)
        (k,.inr f) = mainReadout chart (mainRadial zeta (k,f))
      rw [mainRadial, mainReadout_carry]
      rfl
    · change literalArm (fun t => chart (mainCarryFirst (d := d) B (.inl (pre t))))
        (mainOwnerCode xi) (t,j) = mainReadout chart (mainArms col xi w v ⟨t,j,hj⟩)
      change _ = mainReadout chart
        (rawCodedProduct (mainOwnerCode xi t) (mainOwnerMark xi w v t) (basisSecond j))
      rw [mainReadout_arm]
      unfold literalArm
      change (fun k => mainOwnerCode xi t k •
        radial (chart (mainCarryFirst (d := d) B (.inl (pre t)))) (basisSecond j)) =
        (fun k => mainOwnerCode xi t k • radial (chart (mainOwnerMark xi w v t)) (basisSecond j))
      rw [hmark t]
  exact he.symm ▸ h

#print axioms main_readout_independent
end
end RectangularH3.FortyEight.Fourier.Main
