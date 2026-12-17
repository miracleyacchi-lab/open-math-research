import ShortGenuineAssembly131
import ShortSiteOwners130
import FourierSiteSelection130

/-! Exact sitewise kernel dimensions and actual owner-preserving bases
for the short-width first space. Only a finite owner/site matching is
needed as input to the basis construction. -/
namespace RectangularH3.FortyEight.FourierShort
open Module
open RectangularH3.FortyEight.Fourier.Main
open RectangularH3.Fourier130
noncomputable section

variable {n p q s : ℕ} {Tail : Type*} [AddCommGroup Tail] [Module ℂ Tail]
  [FiniteDimensional ℂ Tail]

def paddedSiteQ (u lam : ℂ) (alpha : Fin n → Fin p → ℂ) (own : Option (Fin n × Fin p)) :
    SqSpace n Tail →ₗ[ℂ] V2 ℂ × (Fin n → ℂ) :=
  (siteQ u lam alpha own).comp (LinearMap.fst ℂ _ _)

omit [FiniteDimensional ℂ Tail] in
theorem paddedSiteQ_onto (u lam : ℂ) (alpha : Fin n → Fin p → ℂ)
    (own : Option (Fin n × Fin p)) (hu : u ≠ 0) (hlam : lam ≠ 0) :
    Function.Surjective (paddedSiteQ (Tail := Tail) u lam alpha own) := by
  intro w
  obtain ⟨v,hv⟩ := siteQ_onto u lam alpha own hu hlam w
  exact ⟨(v,0),hv⟩

theorem shortSite_kernel_dim (u lam : ℂ) (alpha : Fin n → Fin p → ℂ)
    (own : Option (Fin n × Fin p)) (hu : u ≠ 0) (hlam : lam ≠ 0) :
    finrank ℂ (LinearMap.ker (paddedSiteQ (Tail := Tail) u lam alpha own)) =
      2 + finrank ℂ Tail := by
  let Q := paddedSiteQ (Tail := Tail) u lam alpha own
  have h := LinearMap.finrank_range_add_finrank_ker Q
  have hr : LinearMap.range Q = ⊤ := LinearMap.range_eq_top.mpr
    (paddedSiteQ_onto u lam alpha own hu hlam)
  rw [hr,finrank_top] at h
  change finrank ℂ (V2 ℂ × (Fin n → ℂ)) + finrank ℂ (LinearMap.ker Q) =
    finrank ℂ ((V4 ℂ × (Fin n → ℂ)) × Tail) at h
  simp only [Module.finrank_prod, Module.finrank_fin_fun] at h
  change finrank ℂ (LinearMap.ker Q) = _
  omega

def SiteOwnerIndex (own : Option (Fin n × Fin p)) : Type :=
  match own with
  | none => Fin 2
  | some _ => Fin 1

def paddedSiteOwners (u lam : ℂ) (alpha : Fin n → Fin p → ℂ) :
    (own : Option (Fin n × Fin p)) → SiteOwnerIndex own → SqSpace n Tail
  | none, i => (mainSiteOwners u lam i,0)
  | some (h,k), i => (solitaryOrdinaryOwner lam alpha h k i,0)

omit [FiniteDimensional ℂ Tail] in
theorem paddedSiteOwners_zero (u lam : ℂ) (alpha : Fin n → Fin p → ℂ)
    (own : Option (Fin n × Fin p)) (hgap : u-lam ≠ 0) :
    ∀ i, paddedSiteQ u lam alpha own (paddedSiteOwners (Tail := Tail) u lam alpha own i) = 0 := by
  cases own with
  | none =>
    intro i
    exact LinearMap.mem_ker.mp (mainSiteOwners_in_kernel u lam alpha hgap i)
  | some hi =>
    obtain ⟨h,k⟩ := hi
    intro i
    exact LinearMap.mem_ker.mp (solitaryOrdinaryOwner_in_kernel u lam alpha h k i)

omit [FiniteDimensional ℂ Tail] in
theorem paddedSiteOwners_independent (u lam : ℂ) (alpha : Fin n → Fin p → ℂ)
    (own : Option (Fin n × Fin p)) (hu : u ≠ 0) (hlam : lam ≠ 0) (hgap : u-lam ≠ 0) :
    LinearIndependent ℂ (paddedSiteOwners (Tail := Tail) u lam alpha own) := by
  let fst : SqSpace n Tail →ₗ[ℂ] V4 ℂ × (Fin n → ℂ) := LinearMap.fst ℂ _ _
  apply LinearIndependent.of_comp fst
  cases own with
  | none => exact mainSiteOwners_independent u lam hu hlam hgap
  | some hi =>
    obtain ⟨h,k⟩ := hi
    exact solitaryOrdinaryOwner_independent lam alpha h k

set_option maxHeartbeats 200000 in
theorem short_kernel_roster (xi zeta u dummy : ℂ) (lam : Fin q → ℂ)
    (alpha : Fin n → Fin p → ℂ) (wts : Fin p → ℂ)
    (own : Fin q → Option (Fin n × Fin p)) (col : ShortOwner p s n → Fin q)
    (hu : ∀ j : Fin q, u*zeta^j.val ≠ 0) (hlam : ∀ j, lam j ≠ 0)
    (hgap : ∀ j : Fin q, u*zeta^j.val-lam j ≠ 0)
    (hattach : ∀ j, ∃ loc : {o : ShortOwner p s n // col o = j} ↪ SiteOwnerIndex (own j),
      ∀ o, paddedSiteOwners (Tail := Tail) (u*zeta^j.val) (lam j) alpha (own j) (loc o) =
        shortOwnerX xi dummy alpha wts o.val) :
    let k := 2 + finrank ℂ Tail
    ∃ (pre : ShortOwner p s n ↪ Fin q × Fin k) (base : Fin q → Fin k → SqSpace n Tail),
      (∀ o, (pre o).1 = col o) ∧
      (∀ o, base (pre o).1 (pre o).2 = shortOwnerX xi dummy alpha wts o) ∧
      (∀ j l, (base j l).1 ∈ LinearMap.ker (siteQ (u*zeta^j.val) (lam j) alpha (own j))) ∧
      (∀ j, LinearIndependent ℂ (base j)) := by
  classical
  choose loc hloc using hattach
  let k := 2 + finrank ℂ Tail
  let Q (j : Fin q) := paddedSiteQ (Tail := Tail) (u*zeta^j.val) (lam j) alpha (own j)
  let f (j : Fin q) (o : {o : ShortOwner p s n // col o = j}) : SqSpace n Tail :=
    shortOwnerX xi dummy alpha wts o.val
  have hf (j : Fin q) : LinearIndependent ℂ (f j) := by
    rw [show f j = (paddedSiteOwners (u*zeta^j.val) (lam j) alpha (own j) : _ → SqSpace n Tail) ∘ loc j
      from funext (fun o => (hloc j o).symm)]
    exact (paddedSiteOwners_independent _ _ _ _ (hu j) (hlam j) (hgap j)).comp _ (loc j).injective
  have hz (j : Fin q) (o : {o : ShortOwner p s n // col o = j}) : Q j (f j o) = 0 := by
    rw [show f j o = paddedSiteOwners (u*zeta^j.val) (lam j) alpha (own j) (loc j o) from
      (hloc j o).symm]
    exact paddedSiteOwners_zero _ _ _ _ (hgap j) (loc j o)
  have exist (j : Fin q) : Nonempty (KernelRoster (Q j) k (f j)) := by
    have h := kernel_roster (Q j) (f j) (hf j) (hz j)
    have hd : finrank ℂ (LinearMap.ker (Q j)) = k :=
      shortSite_kernel_dim (u*zeta^j.val) (lam j) alpha (own j) (hu j) (hlam j)
    simpa only [hd] using h
  let R (j : Fin q) := Classical.choice (exist j)
  let base (j : Fin q) (l : Fin k) : SqSpace n Tail := (R j).basis l
  let pre := collectSlots col (fun j => (R j).slot)
  refine ⟨pre,base,fun o => rfl, ?_, ?_, ?_⟩
  · exact collected_first_mark col (fun j => (R j).slot) base
      (shortOwnerX xi dummy alpha wts) (fun j o => (R j).owner_eq o)
  · intro j l
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp ((R j).basis l).property)
  · intro j
    exact (R j).basis.linearIndependent.map' (LinearMap.ker (Q j)).subtype
      (Submodule.ker_subtype _)

#print axioms shortSite_kernel_dim
#print axioms short_kernel_roster
end
end RectangularH3.FortyEight.FourierShort
