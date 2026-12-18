import CoreFanScalarProjection197
import CoreFanCompletedSpareProducts197
import CoreFanBaseOnto197

/-! Exact kernel assembly at the literal coordinates. Only the chart's
actual family may instantiate these hypotheses. This theorem does not
assert genericity of the old core witness or the new guard. -/
namespace RectangularH3.FortyEight.SmallWide
open Module

variable {K : Type*} [Field K] {p s k T B E : ℕ}
  {Q H : Type*} [Fintype Q] [Fintype H]

theorem coreFan_assemble_record197 (mark : Fin k ↪ Fin p)
    (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (L : ScalarCoeffs192 K p s k →ₗ[K] (Q → K))
    (Fc : Fin p → (Fin B → K) →ₗ[K] (Q → K))
    (Fs : Fin s → (Fin B → K) →ₗ[K] (Q → K))
    (shift : ScalarCell192 p s k → Fin B → K)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (spareFirst : (j : Fin s) → J j → Fin p ⊕ Fin s → K)
    (spareBasis : (j : Fin s) → Basis (J j) K (Fin B → K))
    (core : H → CoreAmbient197 K (Fin p ⊕ Fin s) (Fin k) (Fin B))
    (onto : Function.Surjective (coreBlockMap196 (Sum.elim Fc Fs)))
    (hcount : Fintype.card H = p*B-E) (hQ : Fintype.card Q=E) (hE : E≤p*B)
    (spareProject : ∀ j u t, spareFirst j u (.inr t)=if t=j then 1 else 0)
    (coreInd : LinearIndependent K core)
    (coreScalarZero : ∀ h u l, core h (u,.inl l)=0)
    (coreSpareZero : ∀ h j z, core h (.inr j,.inr z)=0)
    (scalarKer : ∀ q, scalarLift197 mark extra shift q ∈ LinearMap.ker
      (fullCoreMap196 L (Sum.elim Fc Fs)))
    (spareKer : ∀ j, spareProduct197 (V:=Fin k) (⟨Sum.inr,Sum.inr_injective⟩ : Fin s ↪ Fin p ⊕ Fin s)
      spareFirst spareBasis j ∈ LinearMap.ker (fullCoreMap196 L (Sum.elim Fc Fs)))
    (coreKer : ∀ h, core h ∈ LinearMap.ker (fullCoreMap196 L (Sum.elim Fc Fs))) :
    let scalar := scalarLift197 mark extra shift
    let spare := spareProduct197 (V:=Fin k)
      (⟨Sum.inr,Sum.inr_injective⟩ : Fin s ↪ Fin p ⊕ Fin s) spareFirst spareBasis
    let products := Sum.elim scalar (Sum.elim spare core)
    LinearIndependent K products ∧ Submodule.span K (Set.range products) =
      LinearMap.ker (fullCoreMap196 L (Sum.elim Fc Fs)) := by
  classical
  dsimp only
  let scalar := scalarLift197 mark extra shift
  let owner : Fin s ↪ Fin p ⊕ Fin s := ⟨Sum.inr,Sum.inr_injective⟩
  let spare := spareProduct197 (V:=Fin k) owner spareFirst spareBasis
  let SP := coordinateRestrict196 (K:=K) (fun q : ScalarCell192 p s k => (q.1,(Sum.inl q.2 : Fin k ⊕ Fin B)))
  have hscalar : LinearIndependent K (fun i => SP (scalar i)) := by
    have he : (fun i => SP (scalar i)) = scalarReserveBasis192 K mark extra :=
      funext (scalarLift_project197 mark extra shift)
    rw [he]
    exact (scalarReserveBasis192 K mark extra).linearIndependent
  have happ (j : Σ j, J j) : SP (spare j)=0 := by
    ext q
    change spareFirst j.1 j.2 q.1 * (0:K) = 0
    exact mul_zero _
  have hcapp (h : H) : SP (core h)=0 := by
    ext q
    exact coreScalarZero h q.1 q.2
  -- Separate the old core and spare products by restricting to the
  -- spare first coordinates and the core second coordinates.
  let RP := coordinateRestrict196 (K:=K) (fun q : Fin s × Fin B => ((Sum.inr q.1 : Fin p ⊕ Fin s),(Sum.inr q.2 : Fin k ⊕ Fin B)))
  have hsp : LinearIndependent K (fun j => RP (spare j)) :=
    spareProduct_projected_independent197 (V:=Fin k) owner spareFirst spareBasis spareProject
  have hrpc (h : H) : RP (core h)=0 := by
    ext q
    exact coreSpareZero h q.1 q.2
  have hi := coreFan_record_independent195 scalar spare core SP RP hscalar hsp coreInd happ hcapp hrpc
  refine ⟨hi,?_⟩
  apply coreFan_exact_kernel197 L (Sum.elim Fc Fs) onto scalar spare core ?_ scalarKer spareKer coreKer hi
  simp only [ScalarCell192,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,hcount,hQ]
  have hb (j : Fin s) : Fintype.card (J j) = B := by
    rw [← Module.finrank_eq_card_basis (spareBasis j),Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  simp only [hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (p+s)*k + (s*B + (p*B-E)) + E = (p+s)*(k+B)
  have hp : p*B-E+E=p*B := Nat.sub_add_cancel hE
  rw [Nat.mul_add,Nat.add_mul p s B]
  omega

#print axioms coreFan_assemble_record197
end RectangularH3.FortyEight.SmallWide
