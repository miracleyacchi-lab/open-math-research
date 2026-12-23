import PaperNativeLambdaReach1520
import PaperAssignedCellPhysical1442
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Dimension.Free

namespace RectangularH3.PaperPencil
open Matrix Module LinearMap MvPolynomial
noncomputable section

variable {R O I J U E H Z G W D Q : Type}
variable [Fintype R] [Fintype O] [Fintype I] [Fintype J] [Fintype U]
 [Fintype E] [Fintype H] [DecidableEq H] [Fintype Z] [Fintype G] [Fintype W] [Fintype D] [Fintype Q]

/-- Physical input at one raw point, with the full r-row label set.
The assigned-cell labels index only the marked subset, and remain
fixed as Gamma and the support move. The lower bound on each physical
intersection applies to every maximal regular support of this same
raw point. -/
structure PaperRawMaxContact1550 (mark : I→R) (A : (I×J)⊕U→E→ℂ) where
  K : R→Submodule ℂ (E→ℂ)
  Gamma : Matrix O R ℂ
  F : ∀i,K i
  P : Submodule ℂ (E→ℂ)
  hspan : LinearMap.range (paperSupport1405 K F)=P
  hF : paperGammaMap1405 K Gamma F=0
  hMax : ∀ M : Matrix O R ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K M))≤
    finrank ℂ (LinearMap.range (paperGammaMap1405 K Gamma))
  hSupportMax : ∀ (M : Matrix O R ℂ) (v : ∀i,K i),
    finrank ℂ (LinearMap.range (paperGammaMap1405 K M)) =
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Gamma)) →
    paperGammaMap1405 K M v=0 →
    finrank ℂ (LinearMap.range (paperSupport1405 K v))≤finrank ℂ P
  hp : finrank ℂ P=Fintype.card H
  hG : ∀ i,finrank ℂ ((K i)⊓P : Submodule ℂ (E→ℂ))=Fintype.card G
  hD : Fintype.card D≤
    (finrank ℂ (LinearMap.ker (paperGammaMap1405 K Gamma))+Fintype.card O*finrank ℂ P)-
      Fintype.card R*Fintype.card G
  hMin : ∀ (M : Matrix O R ℂ) (v : ∀i,K i),
    finrank ℂ (LinearMap.range (paperGammaMap1405 K M)) =
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Gamma)) →
    paperGammaMap1405 K M v=0 →
    finrank ℂ (LinearMap.range (paperSupport1405 K v))=Fintype.card H →
    ∀ i, Fintype.card G≤finrank ℂ ((K (mark i))⊓LinearMap.range (paperSupport1405 K v) : Submodule ℂ (E→ℂ))
  hCells : ∀ i j y, y∈K (mark i)→(A (.inl (i,j)))⬝ᵥy=0

/-- Consume the actual, fixed-raw, maximal Gamma/support incidence and
the lower intersection bound. For each selected nonzero joint polynomial,
first specialize its lambda variables to a constant to obtain a nonzero
raw polynomial. Then at that *same* actual raw point use the native
lambda reach theorem. Only a g-dimensional subspace of the original
physical intersection is used. This proves (32), rather than introducing
a new unconsumed joint-open hypothesis. -/
theorem paper_actual_raw_contact_count1550
    (mark : I→R)
    (hE : Fintype.card E=Fintype.card H+Fintype.card Z)
    (hH : Fintype.card H=Fintype.card G+Fintype.card W)
    (hQ : Fintype.card (H→E)=1+Fintype.card Q)
    (hRaw : ∀ q : MvPolynomial (((I×J)⊕U)×E) ℂ,q≠0 →
      ∃ A : (I×J)⊕U→E→ℂ,
        Nonempty (PaperRawMaxContact1550 (O:=O) (H:=H) (G:=G) (D:=D) mark A) ∧
        eval (fun t=>A t.1 t.2) q≠0) :
    Fintype.card D+Fintype.card I*Fintype.card J*Fintype.card G ≤
    Fintype.card H*Fintype.card Z+
      Fintype.card I*Fintype.card W*Fintype.card G := by
  classical
  apply paper_shared_contact_count1442 (I:=I) (J:=J) (U:=U) (E:=E) (H:=H) (Z:=Z)
    (G:=G) (W:=W) (D:=D) (Q:=Q) hE hH hQ
  intro q hq
  obtain ⟨v,hv⟩ : ∃ v : PaperCellOutput1442 I J U E H D→ℂ,eval v q≠0 := by
    by_contra! hn
    exact hq (MvPolynomial.funext fun w=>(hn w).trans (map_zero _).symm)
  let a0 := v ∘ Sum.inl
  let l0 := v ∘ Sum.inr
  let qr : MvPolynomial (((I×J)⊕U)×E) ℂ := bind₁ (Sum.elim X (C ∘ l0)) q
  have hqr (a : ((I×J)⊕U)×E→ℂ) : eval a qr = eval (Sum.elim a l0) q := by
    change aeval a (bind₁ (Sum.elim X (C ∘ l0)) q) = aeval (Sum.elim a l0) q
    rw [aeval_bind₁]
    have he : (fun t=>aeval a (Sum.elim X (C ∘ l0) t))=Sum.elim a l0 := by
      funext t
      rcases t with a|l <;> simp
    rw [he]
  have hqr0 : qr≠0 := by
    intro h
    have he := hqr a0
    rw [h,map_zero,show Sum.elim a0 l0=v from by funext t; cases t <;> rfl] at he
    exact hv he.symm
  obtain ⟨A,⟨rec⟩,hA⟩ := hRaw qr hqr0
  let a (t : ((I×J)⊕U)×E) := A t.1 t.2
  let ql : MvPolynomial (D×(H→E)) ℂ := bind₁ (Sum.elim (C ∘ a) X) q
  have hql (l : D×(H→E)→ℂ) : eval l ql=eval (Sum.elim a l) q := by
    change aeval l (bind₁ (Sum.elim (C ∘ a) X) q)=aeval (Sum.elim a l) q
    rw [aeval_bind₁]
    have he : (fun t=>aeval l (Sum.elim (C ∘ a) X t))=Sum.elim a l := by
      funext t
      cases t <;> simp
    rw [he]
  have hql0 : ql≠0 := by
    intro h
    have he := hql l0
    rw [h,map_zero,←hqr] at he
    exact hA he.symm
  obtain ⟨lam,M,F',V,hMax,hF',hV,hRange,hLam,hNZ⟩ :=
    paper_native_lambda_reach1520 rec.K rec.Gamma rec.F rec.P rec.hspan rec.hF
      rec.hMax rec.hSupportMax (Fintype.card G) rec.hG hE rec.hp rec.hD ql hql0
  let P' := LinearMap.range (paperSupport1405 rec.K F')
  have hp : finrank ℂ P'=Fintype.card H := by
    rw [show P'=LinearMap.range (paperSupport1405 rec.K F') from rfl,←hRange,←Matrix.rank]
    exact hV
  have hMin (i : I) : Fintype.card G≤finrank ℂ (rec.K (mark i)⊓P' : Submodule ℂ (E→ℂ)) :=
    rec.hMin M F' hMax hF' hp i
  have hExist (i : I) : ∃ N : (G→ℂ)→ₗ[ℂ] (E→ℂ),
      Function.Injective N ∧ LinearMap.range N≤rec.K (mark i)⊓P' := by
    have hd : finrank ℂ (G→ℂ)≤finrank ℂ (rec.K (mark i)⊓P' : Submodule ℂ (E→ℂ)) := by simpa using hMin i
    obtain ⟨B,hB⟩ := finrank_le_iff_exists_linearMap.mp hd
    let N := (rec.K (mark i)⊓P' : Submodule ℂ (E→ℂ)).subtype.comp B
    refine ⟨N,Subtype.val_injective.comp hB,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (B x).property
  choose N hNi hNr using hExist
  let Pi (i : I) := LinearMap.range (N i)
  refine ⟨A,lam,P',Pi,hp,fun i=>(hNr i).trans inf_le_right,?_,?_,⟨V,hRange,hLam⟩,?_⟩
  · intro i
    exact (LinearEquiv.ofInjective (N i) (hNi i)).finrank_eq.symm.trans (by simp)
  · intro i j y hy
    exact rec.hCells i j y ((hNr i).trans inf_le_left hy)
  · rw [hql] at hNZ
    exact hNZ

#print axioms paper_actual_raw_contact_count1550
end
end RectangularH3.PaperPencil
