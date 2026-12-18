import CoreFanReserveSlots192
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Equiv.Basic

/-! CORE_FANS §3 literal scalar basis. The change of basis is a
square-zero shear, so independence and spanning do not have to be
assumed and no large determinant is evaluated. -/
namespace RectangularH3.FortyEight.SmallWide
open Module
open scoped BigOperators

abbrev ScalarCell192 (p s k : ℕ) := (Fin p ⊕ Fin s) × Fin k
abbrev ScalarCoeffs192 (K : Type*) (p s k : ℕ) := ScalarCell192 p s k → K

variable (K : Type*) [Field K] {p s k T : ℕ} (mark : Fin k ↪ Fin p)
variable (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))

abbrev baseCell192 (x : ReserveCell192 mark) : ScalarCell192 p s k :=
  (.inl x.val.1,x.val.2)

abbrev addedCell192 (x : ReserveCell192 mark) : ScalarCell192 p s k :=
  (.inr (extra x).1,x.val.2)

noncomputable def scalarBump192 :
    ScalarCoeffs192 K p s k →ₗ[K] ScalarCoeffs192 K p s k :=
  ∑ x : ReserveCell192 mark,
    (LinearMap.single K (fun _ : ScalarCell192 p s k => K) (addedCell192 mark extra x)).comp
      (LinearMap.proj (baseCell192 mark x))

theorem scalarBump_base_zero192 (u : ScalarCoeffs192 K p s k) (i : Fin p) (l : Fin k) :
    scalarBump192 K mark extra u (.inl i,l)=0 := by
  classical
  simp [scalarBump192, LinearMap.sum_apply, Finset.sum_apply, Prod.ext_iff]

theorem scalarBump_square_zero192 (u : ScalarCoeffs192 K p s k) :
    scalarBump192 K mark extra (scalarBump192 K mark extra u)=0 := by
  classical
  let v := scalarBump192 K mark extra u
  change (∑ x : ReserveCell192 mark,
    (LinearMap.single K (fun _ : ScalarCell192 p s k => K) (addedCell192 mark extra x)).comp
      (LinearMap.proj (baseCell192 mark x))) v=0
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro x _
  have hv : v (baseCell192 mark x)=0 := scalarBump_base_zero192 K mark extra u _ _
  simp [hv]

noncomputable def scalarShear192 :
    ScalarCoeffs192 K p s k ≃ₗ[K] ScalarCoeffs192 K p s k :=
  LinearEquiv.ofLinearMap
    (LinearMap.id+scalarBump192 K mark extra) (LinearMap.id-scalarBump192 K mark extra)
    (by
      apply LinearMap.ext
      intro u
      change (u - scalarBump192 K mark extra u) +
        scalarBump192 K mark extra (u - scalarBump192 K mark extra u)=u
      rw [map_sub,scalarBump_square_zero192,sub_zero,sub_add_cancel])
    (by
      apply LinearMap.ext
      intro u
      change (u + scalarBump192 K mark extra u) -
        scalarBump192 K mark extra (u + scalarBump192 K mark extra u)=u
      rw [map_add,scalarBump_square_zero192,add_zero]
      abel)

noncomputable def scalarReserveBasis192 :
    Basis (ScalarCell192 p s k) K (ScalarCoeffs192 K p s k) :=
  (Pi.basisFun K _).map (scalarShear192 K mark extra)

private theorem baseCell_injective192 : Function.Injective (baseCell192 (s:=s) mark) := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (Sum.inl.inj (congrArg (fun q : ScalarCell192 p s k => q.1) h))
    (congrArg (fun q : ScalarCell192 p s k => q.2) h)

theorem scalarReserveBasis_nonmark192 (x : ReserveCell192 mark) :
    scalarReserveBasis192 K mark extra (baseCell192 mark x) =
      Pi.single (baseCell192 mark x) 1+Pi.single (addedCell192 mark extra x) 1 := by
  classical
  simp only [scalarReserveBasis192,Basis.map_apply,Pi.basisFun_apply]
  change Pi.single (baseCell192 mark x) 1 +
    scalarBump192 K mark extra (Pi.single (baseCell192 mark x) 1) = _
  congr 1
  unfold scalarBump192
  rw [LinearMap.sum_apply,Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    have hd : baseCell192 (s:=s) mark x ≠ baseCell192 mark y :=
      fun h => hne ((baseCell_injective192 (s:=s) mark h).symm)
    simp [hd]
  · simp

theorem scalarReserveBasis_mark192 (l : Fin k) :
    scalarReserveBasis192 K mark extra (.inl (mark l),l) =
      Pi.single (.inl (mark l),l) 1 := by
  classical
  simp only [scalarReserveBasis192,Basis.map_apply,Pi.basisFun_apply]
  change Pi.single (.inl (mark l),l) 1 +
    scalarBump192 K mark extra (Pi.single (.inl (mark l),l) 1) = _
  rw [add_eq_left]
  unfold scalarBump192
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro y hy
  have hn : ((.inl (mark l),l) : ScalarCell192 p s k) ≠ baseCell192 mark y := by
    intro he
    have h2 := congrArg Prod.snd he
    have h1 := Sum.inl.inj (congrArg Prod.fst he)
    exact y.property (h1.symm.trans (congrArg mark h2))
  simp [hn]

theorem scalarReserveBasis_spare192 (j : Fin s) (l : Fin k) :
    scalarReserveBasis192 K mark extra (.inr j,l) = Pi.single (.inr j,l) 1 := by
  classical
  simp only [scalarReserveBasis192,Basis.map_apply,Pi.basisFun_apply]
  change Pi.single (.inr j,l) 1 +
    scalarBump192 K mark extra (Pi.single (.inr j,l) 1) = _
  simp [scalarBump192, LinearMap.sum_apply, Prod.ext_iff]

/-- With the literal basis fixed, arbitrary independent scalar
prescriptions extend to ONE linear map without moving any mark.
The target can be the actual base core quotient. -/
theorem scalarReservePrescription192 {Q : Type*} [AddCommGroup Q] [Module K Q]
    (v : ReserveNonmark192 mark s → Q) :
    ∃ L : ScalarCoeffs192 K p s k →ₗ[K] Q,
      (∀ j l, L (Pi.single (.inr j,l) 1)=v (.inl (j,l))) ∧
      (∀ x : ReserveCell192 mark,
        L (Pi.single (baseCell192 mark x) 1+Pi.single (addedCell192 mark extra x) 1)=v (.inr x)) ∧
      ∀ l, L (Pi.single (.inl (mark l),l) 1)=0 := by
  classical
  let value (z : ScalarCell192 p s k) : Q :=
    match z.1 with
    | .inr j => v (.inl (j,z.2))
    | .inl i => if h : i ≠ mark z.2 then v (.inr ⟨(i,z.2),h⟩) else 0
  let L := (scalarReserveBasis192 K mark extra).constr K value
  have hval (x : ScalarCell192 p s k) : L (scalarReserveBasis192 K mark extra x)=value x :=
    (scalarReserveBasis192 K mark extra).constr_basis K value x
  refine ⟨L,?_,?_,?_⟩
  · intro j l
    simpa only [scalarReserveBasis_spare192] using
      hval ((.inr j,l) : ScalarCell192 p s k)
  · intro x
    rw [← scalarReserveBasis_nonmark192 K mark extra,hval]
    simp [value,baseCell192,x.property]
  · intro l
    rw [← scalarReserveBasis_mark192 K mark extra,hval]
    simp [value]

#print axioms scalarReservePrescription192
#print axioms scalarReserveBasis_nonmark192
#print axioms scalarReserveBasis_mark192
#print axioms scalarReserveBasis_spare192
end RectangularH3.FortyEight.SmallWide
