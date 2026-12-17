import FourierMainProjected130
import FourierOffOwnerExpand130

/-! Main conic branch: exact coded baseline, added Fourier radial copies,
and only physically present off-owner columns. No virtual arm is included. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129
noncomputable section

variable {O Tail : Type*} [Fintype O] [DecidableEq O] [AddCommGroup Tail] [Module ℂ Tail]
  {p q n s d : ℕ}

abbrev MainMarked (p s : ℕ) := {k : Fin p // k ∈ marked129 p s}
abbrev MainOwner (O : Type*) (p s : ℕ) :=
  Fin p ⊕ MainMarked p s ⊕ (O × Fin p)

def mainOwnerMark (xi : ℂ) (w : Fin p → ℂ) (v : O → Fin p → ℂ) :
    MainOwner O p s → MainSpace O Tail
  | .inl k => mainB (xi^k.val)
  | .inr (.inl k) => mainA (w k.val)
  | .inr (.inr k) => embedOrdinary k.1 (v k.1 k.2)

def mainOwnerCode (xi : ℂ) : MainOwner O p s → Fin p → ℂ
  | .inl k => Pi.single k 1
  | .inr (.inl k) => charAt xi k.val
  | .inr (.inr k) => Pi.single k.2 1

def mainRadial (zeta : ℂ) (t : Fin p × MainMarked q d) : Fin p → Fin q → MainSpace O Tail :=
  rawCodedProduct (Pi.single t.1 1) mainW (charAt zeta t.2.val)

abbrev MainFree (col : MainOwner O p s → Fin q) := OffRoster (fun t j => j ≠ col t)

def mainArms (col : MainOwner O p s → Fin q) (xi : ℂ) (w : Fin p → ℂ)
    (v : O → Fin p → ℂ) : MainFree col → Fin p → Fin q → MainSpace O Tail :=
  offArmColumn (fun t j => j ≠ col t) (mainOwnerCode xi) (mainOwnerMark xi w v)

abbrev MainIndex (col : MainOwner O p s → Fin q) (n d : ℕ) :=
  CodedBaselineIndex (Fin p) (Fin q) n ⊕ (Fin p × MainMarked q d) ⊕ MainFree col

def mainPhysicalColumns {π : Fin q → MainSpace O Tail →ₗ[ℂ] Target O}
    (B : ∀ j, Module.Basis (Fin n) ℂ (LinearMap.ker (π j)))
    (col : MainOwner O p s → Fin q) (xi zeta : ℂ) (w : Fin p → ℂ) (v : O → Fin p → ℂ) :
    MainIndex col n d → Fin p → Fin q → MainSpace O Tail :=
  Sum.elim (baselineOfBases B) (Sum.elim (mainRadial zeta) (mainArms col xi w v))

/-- The β coefficient of the literal base arm, padded only at the owner. -/
def baseCoeff (col : MainOwner O p s → Fin q) (f : MainFree col → ℂ)
    (j : Fin q) (k : Fin p) : ℂ :=
  paddedOffCoeff (fun t j => j ≠ col t) f (.inl k) j

/-- The γ coefficient exists only for marked frequencies and off-own slots. -/
def extraCoeff (col : MainOwner O p s → Fin q) (f : MainFree col → ℂ)
    (j : Fin q) (k : Fin p) : ℂ :=
  if h : k ∈ marked129 p s then paddedOffCoeff (fun t j => j ≠ col t) f (.inr (.inl ⟨k,h⟩)) j else 0

def ordinaryCoeff (col : MainOwner O p s → Fin q) (f : MainFree col → ℂ)
    (o : O) (j : Fin q) (k : Fin p) : ℂ :=
  paddedOffCoeff (fun t j => j ≠ col t) f (.inr (.inr (o,k))) j

def frequencyCoeff (f : Fin p × MainMarked q d → ℂ) (a : Fin p) (i : Fin q) : ℂ :=
  if h : i ∈ marked129 q d then f (a,⟨i,h⟩) else 0

def radialCoeff (zeta : ℂ) (f : Fin p × MainMarked q d → ℂ) (j : Fin q) (a : Fin p) : ℂ :=
  ∑ i ∈ marked129 q d, charAt zeta i j*frequencyCoeff f a i

theorem mainArms_expanded (col : MainOwner O p s → Fin q) (xi : ℂ) (w : Fin p → ℂ)
    (v : O → Fin p → ℂ) (f : MainFree col → ℂ) (a : Fin p) (j : Fin q) :
    (∑ t, f t • mainArms (Tail := Tail) col xi w v t) a j =
      baseCoeff col f j a • mainB (xi^a.val) +
      (∑ k, (extraCoeff col f j k*charAt xi k a) • mainA (w k)) +
      (∑ o, ordinaryCoeff col f o j a • embedOrdinary o (v o a)) := by
  classical
  rw [mainArms,sum_offArmColumn_apply]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,mainOwnerMark,mainOwnerCode]
  have hBase (c : Fin p → ℂ) (u : Fin p → MainSpace O Tail) :
      (∑ k, (c k * (Pi.single k (1:ℂ) : Fin p → ℂ) a) • u k) = c a • u a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb.symm]
    · simp
  rw [← add_assoc]
  congr 1
  · congr 1
    · exact hBase (baseCoeff col f j) _
    · rw [← Finset.sum_subset (Finset.subset_univ (marked129 p s))]
      · rw [Finset.sum_subtype (marked129 p s) (fun _ => Iff.rfl)]
        apply Finset.sum_congr rfl
        intro k _
        simp [extraCoeff]
      · intro k _ h
        simp [extraCoeff,h]
  · apply Finset.sum_congr rfl
    intro o _
    exact hBase (ordinaryCoeff col f o j) _

omit [Fintype O] [DecidableEq O] in
theorem mainRadials_expanded (zeta : ℂ) (f : Fin p × MainMarked q d → ℂ) (a : Fin p) (j : Fin q) :
    (∑ t, f t • mainRadial (O := O) (Tail := Tail) zeta t) a j =
      radialCoeff zeta f j a • mainW := by
  classical
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,mainRadial,rawCodedProduct]
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same,one_mul,smul_smul,radialCoeff,Finset.sum_smul]
    rw [Finset.sum_subtype (marked129 q d)]
    · apply Finset.sum_congr rfl
      intro k hk
      simp [frequencyCoeff,mul_comm]
    · intro k
      rfl
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi.symm]
  · simp

theorem main_literal_expanded {π : Fin q → MainSpace O Tail →ₗ[ℂ] Target O}
    (B : ∀ j, Module.Basis (Fin n) ℂ (LinearMap.ker (π j)))
    (col : MainOwner O p s → Fin q) (xi zeta : ℂ) (w : Fin p → ℂ) (v : O → Fin p → ℂ)
    (f : MainIndex col n d → ℂ) :
    (∑ t, f t • mainPhysicalColumns B col xi zeta w v t) =
      (∑ t, f (.inl t) • baselineOfBases B t) +
      actualMainSum xi w v
        (baseCoeff col (fun t => f (.inr (.inr t))))
        (extraCoeff col (fun t => f (.inr (.inr t))))
        (radialCoeff zeta (fun t => f (.inr (.inl t))))
        (ordinaryCoeff col (fun t => f (.inr (.inr t)))) := by
  classical
  simp only [Fintype.sum_sum_type,mainPhysicalColumns,Sum.elim_inl,Sum.elim_inr]
  congr 1
  funext a j
  simp only [Pi.add_apply]
  rw [mainRadials_expanded,mainArms_expanded,actualMainSum]
  exact add_comm _ _

omit [Fintype O] [DecidableEq O] in
theorem mainArms_coeff_zero {col : MainOwner O p s → Fin q} (f : MainFree col → ℂ)
    (hb : baseCoeff col f = 0) (he : extraCoeff col f = 0) (ho : ordinaryCoeff col f = 0) :
    ∀ i, f i = 0 := by
  rintro ⟨k,j,hj⟩
  cases k with
  | inl k =>
    have h := congrFun (congrFun hb j) k
    simpa [baseCoeff,paddedOffCoeff,hj] using h
  | inr k =>
    cases k with
    | inl k =>
      have h := congrFun (congrFun he j) k.val
      simpa [extraCoeff,paddedOffCoeff,hj] using h
    | inr k =>
      have h := congrFun (congrFun (congrFun ho k.1) j) k.2
      simpa [ordinaryCoeff,paddedOffCoeff,hj] using h

#print axioms main_literal_expanded
#print axioms mainArms_coeff_zero
end
end RectangularH3.FortyEight.Fourier.Main
