import PacketCharts
import ModularLift

namespace RectangularH3.External.Upper47

open MvPolynomial RectangularH3.Packet
noncomputable section
set_option maxHeartbeats 400000

/-- Raw coordinates belong to unmarked products only. The marked products are
fixed coordinate tensors of the layout, not extra free parameters. -/
structure MarkedLayout (G : Type*) where
  a : Nat
  width : G → Nat
  unmarked : G → Nat
  mark : (g : G) → Option (Fin a × Fin (width g))

def GroupVar {G : Type*} (L : MarkedLayout G) (g : G) : Type :=
  Fin (L.unmarked g) × (Fin L.a ⊕ Fin (L.width g))

abbrev SharedVar {G : Type*} (L : MarkedLayout G) := (g : G) × GroupVar L g

/-- Subtype of the common variables; when src=tgt it contains one group,
not two copies with a posteriori equal parameters. -/
abbrev PairVar {G : Type*} (L : MarkedLayout G) (src tgt : G) :=
  {z : SharedVar L // z.1=src ∨ z.1=tgt}

def srcVar {G : Type*} (L : MarkedLayout G) (src tgt : G) (i : GroupVar L src) :
    PairVar L src tgt := ⟨⟨src,i⟩,Or.inl rfl⟩

def tgtVar {G : Type*} (L : MarkedLayout G) (src tgt : G) (i : GroupVar L tgt) :
    PairVar L src tgt := ⟨⟨tgt,i⟩,Or.inr rfl⟩

theorem self_var_same {G : Type*} (L : MarkedLayout G) (g : G) (i : GroupVar L g) :
    srcVar L g g i = tgtVar L g g i := rfl

theorem distinct_groups_distinct_vars {G : Type*} (L : MarkedLayout G)
    {g h : G} (hne : g≠h) (i : GroupVar L g) (j : GroupVar L h) :
    srcVar L g h i ≠ tgtVar L g h j := by
  intro e
  exact hne (congrArg (fun z : PairVar L g h => z.val.1) e)

/-- One square minor selected on the actual polynomial family. This also
represents the source/target independence and private-kernel pivot minors. -/
structure RawMinor (σ : Type*) where
  size : Nat
  matrix : Matrix (Fin size) (Fin size) (MvPolynomial σ ℤ)

namespace RawMinor

variable {σ : Type*}

def atInt (M : RawMinor σ) (x : σ → ℤ) : Matrix (Fin M.size) (Fin M.size) ℤ :=
  M.matrix.map (MvPolynomial.eval x)

def atComplex (M : RawMinor σ) (x : σ → ℂ) : Matrix (Fin M.size) (Fin M.size) ℂ :=
  M.matrix.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) x)

theorem eval_complex_det (M : RawMinor σ) (x : σ → ℂ) :
    eval x (MvPolynomial.map (Int.castRingHom ℂ) M.matrix.det) =
      (M.atComplex x).det := by
  rw [MvPolynomial.eval_map]
  change (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) x) M.matrix.det = _
  exact RingHom.map_det _ _

theorem atComplex_int (M : RawMinor σ) (x : σ → ℤ) :
    M.atComplex (fun i => (x i : ℂ)) = (M.atInt x).map (Int.castRingHom ℂ) := by
  ext i j
  exact (MvPolynomial.eval₂_comp (Int.castRingHom ℂ) x (M.matrix i j)).symm

theorem chart_of_mod_witness {p : Nat} (M : RawMinor σ) (x₀ : σ → ℤ)
    (hmod : ((M.atInt x₀).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    Chart (fun x => (M.atComplex x).det ≠ 0) := by
  let P := MvPolynomial.map (Int.castRingHom ℂ) M.matrix.det
  have hlift : (M.atComplex (fun i => (x₀ i : ℂ))).det ≠ 0 := by
    rw [M.atComplex_int]
    exact RectangularH3.int_det_nonzero_of_mod _ hmod
  have he : eval (fun i => (x₀ i : ℂ)) P ≠ 0 := by
    rw [show P=MvPolynomial.map (Int.castRingHom ℂ) M.matrix.det from rfl, M.eval_complex_det]
    exact hlift
  refine ⟨P,fun z => he (by rw [z,map_zero]),fun x hx => ?_⟩
  change (M.atComplex x).det ≠ 0
  rw [← M.eval_complex_det]
  exact hx

end RawMinor

theorem pull_local_chart {σ : Type*} (S : σ → Prop)
    {A : (Subtype S → ℂ) → Prop} (h : Chart A) :
    Chart (fun w : σ → ℂ => A (fun z => w z.val)) := by
  obtain ⟨P,hP,hA⟩ := h
  refine ⟨rename Subtype.val P, ?_,fun w hw => ?_⟩
  · intro hz
    apply hP
    apply MvPolynomial.rename_injective (R:=ℂ) Subtype.val Subtype.val_injective
    simpa only [map_zero] using hz
  · rw [MvPolynomial.eval_rename] at hw
    exact hA _ hw

/-- A gate certificate must use one integer point for all the independence,
private-kernel pivot and reduced rank minors of this ordered pair. -/
structure LocalMinorCertificate (p : Nat) (σ : Type*) where
  count : Nat
  minor : Fin count → RawMinor σ
  witness : σ → ℤ
  nonzero : ∀ i, (((minor i).atInt witness).map (Int.castRingHom (ZMod p))).det ≠ 0

namespace LocalMinorCertificate

variable {p : Nat} {σ : Type*}

def good (C : LocalMinorCertificate p σ) (x : σ → ℂ) : Prop :=
  ∀ j, ((C.minor j).atComplex x).det ≠ 0

theorem good_open (C : LocalMinorCertificate p σ) : Chart C.good :=
  Chart.all (ι := Fin C.count)
    (A := fun j (x : σ → ℂ) => ((C.minor j).atComplex x).det ≠ 0)
    (fun j => (C.minor j).chart_of_mod_witness C.witness (C.nonzero j))

end LocalMinorCertificate

/-- One common integral assignment for the actual groups of one marked record.
Different gate certificates may use different local witnesses. The output
never gives separate variables to a shared group or a self pair. -/
theorem common_raw_minor_witness {G I : Type*} [Fintype I] {p : Nat}
    (L : MarkedLayout G) (source target : I → G)
    (C : ∀ i, LocalMinorCertificate p (PairVar L (source i) (target i))) :
    ∃ w : SharedVar L → ℕ, ∀ i j,
       (((C i).minor j).atComplex (fun z => (w z.val : ℂ))).det ≠ 0 := by
  let A : I → (SharedVar L → ℂ) → Prop := fun i w =>
    (C i).good (fun z => w z.val)
  have hA (i : I) : Chart (A i) :=
    pull_local_chart (fun z : SharedVar L => z.1=source i ∨ z.1=target i)
      (A := (C i).good) (C i).good_open
  have h := Chart.all (A:=A) hA
  obtain ⟨P,hP,hgate⟩ := h
  obtain ⟨x,hx⟩ := ResearchVerification.Friedland.BoundedGrid.Grid.nonvanishing
    P P.totalDegree hP le_rfl
  refine ⟨fun z => (x z).val,?_⟩
  intro i j
  exact hgate (fun z => ((x z).val : ℂ)) hx i j

/-- Pointwise readback is an independent obligation: the chosen minors
must imply the literal source/target equations, not just numerical rank. -/
theorem common_raw_gates {G I : Type*} [Fintype I] {p : Nat}
    (L : MarkedLayout G) (source target : I → G)
    (C : ∀ i, LocalMinorCertificate p (PairVar L (source i) (target i)))
    (A : ∀ i, (PairVar L (source i) (target i) → ℂ) → Prop)
    (hread : ∀ i x, (∀ j, (((C i).minor j).atComplex x).det ≠ 0) → A i x) :
    ∃ w : SharedVar L → ℕ, ∀ i, A i (fun z => (w z.val : ℂ)) := by
  obtain ⟨w,hw⟩ := common_raw_minor_witness L source target C
  exact ⟨w,fun i => hread i _ (hw i)⟩

#print axioms self_var_same
#print axioms common_raw_minor_witness
#print axioms common_raw_gates
end
end RectangularH3.External.Upper47
