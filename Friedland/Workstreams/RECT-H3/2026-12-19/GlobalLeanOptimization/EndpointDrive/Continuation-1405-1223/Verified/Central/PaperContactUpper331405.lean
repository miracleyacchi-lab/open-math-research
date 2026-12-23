import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.PaperPencil
open Module LinearMap
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I : Type*} [Fintype I]

/-- The literal movement space of V24 §7.4: an operator on the
same actual P, tested on the actual labelled kernel columns F_i.
No independent target space is introduced. -/
def paperContactMovement1405 (P : Submodule ℂ W) (K : I → Submodule ℂ W)
    (F : I → P) : Submodule ℂ (P →ₗ[ℂ] W ⧸ P) :=
  ⨅ i, ((K i).map P.mkQ).comap (LinearMap.applyₗ (F i))

omit [FiniteDimensional ℂ W] [Fintype I] in
theorem paper_contact_mem1405 (P : Submodule ℂ W) (K : I → Submodule ℂ W)
    (F : I → P) (U : P →ₗ[ℂ] W ⧸ P) :
    U ∈ paperContactMovement1405 P K F ↔
      ∀ i, U (F i) ∈ (K i).map P.mkQ := by
  simp [paperContactMovement1405]

/-- The actual image of K_i in W/P has dimension dim K_i-dim(K_i∩P). -/
theorem paper_contact_quotient_dim1405 (P K : Submodule ℂ W) :
    finrank ℂ (K.map P.mkQ) +
      finrank ℂ (K ⊓ P : Submodule ℂ W) = finrank ℂ K := by
  let A := P.mkQ.comp K.subtype
  have hker : LinearMap.ker A = (K⊓P).comap K.subtype := by
    ext x
    show A x=0 ↔ _
    change (Submodule.Quotient.mk x.val : W ⧸ P)=0 ↔ x.val∈K⊓P
    rw [Submodule.Quotient.mk_eq_zero]
    simp [x.property]
  have hrange : LinearMap.range A = K.map P.mkQ := by
    change LinearMap.range (P.mkQ.comp K.subtype)=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hdim := A.finrank_range_add_finrank_ker
  have e := Submodule.comapSubtypeEquivOfLe (inf_le_left : K⊓P≤K)
  have hk := e.finrank_eq
  have hk' := congrArg (fun S : Submodule ℂ K => finrank ℂ S) hker
  have hr := congrArg (fun S : Submodule ℂ (W ⧸ P) => finrank ℂ S) hrange
  omega

/-- V24 (33), genuine upper bound D1≤p(d-g). Select a basis from
the actual F_i which span P and restrict the *same* operator U to
those columns. Its values lie in the respective actual K_i images;
this restriction is injective. -/
theorem paper_contact_D1_upper331405
    (P : Submodule ℂ W) (K : I → Submodule ℂ W) (F : I → P)
    (hspan : Submodule.span ℂ (Set.range F)=⊤)
    (d g : ℕ) (hK : ∀ i, finrank ℂ (K i)=d)
    (hG : ∀ i, finrank ℂ ((K i)⊓P : Submodule ℂ W)=g) :
    finrank ℂ (paperContactMovement1405 P K F) ≤ finrank ℂ P*(d-g) := by
  classical
  let b := Module.Basis.ofSpan (K:=ℂ) hspan.ge
  let J := (linearIndepOn_empty ℂ (id : P→P)).extend (Set.empty_subset (Set.range F))
  change Basis J ℂ P at b
  let _ : Finite J := Set.Finite.to_subtype ((Set.finite_range F).subset (LinearIndepOn.extend_subset _ _))
  let _ : Fintype J := Fintype.ofFinite J
  have hb : Set.range b ⊆ Set.range F := Module.Basis.ofSpan_subset hspan.ge
  have hF (j : J) : ∃ i, F i=b j := hb ⟨j,rfl⟩
  choose pick hPick using hF
  let M := paperContactMovement1405 P K F
  let Q (j : J) := (K (pick j)).map P.mkQ
  let read : M →ₗ[ℂ] (∀ j, Q j) :=
    LinearMap.pi fun j =>
      ((LinearMap.applyₗ (b j)).comp M.subtype).codRestrict (Q j) (fun U => by
        change U.val (b j)∈(K (pick j)).map P.mkQ
        rw [←hPick j]
        exact (paper_contact_mem1405 P K F U.val).mp U.property (pick j))
  have hinj : Function.Injective read := by
    intro u v huv
    apply Subtype.ext
    apply b.ext
    intro j
    exact congrArg (fun h : (∀ j, Q j) => (h j).val) huv
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  have hQ (j : J) : finrank ℂ (Q j)=d-g := by
    have h := paper_contact_quotient_dim1405 P (K (pick j))
    rw [hK (pick j),hG (pick j)] at h
    change finrank ℂ ((K (pick j)).map P.mkQ)=d-g
    omega
  rw [Module.finrank_pi_fintype] at hdim
  simp only [hQ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hdim
  rw [←Module.finrank_eq_card_basis b] at hdim
  exact hdim

#print axioms paper_contact_quotient_dim1405
#print axioms paper_contact_D1_upper331405
end
end RectangularH3.PaperPencil
