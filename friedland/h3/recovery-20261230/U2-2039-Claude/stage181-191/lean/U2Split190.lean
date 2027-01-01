import U2Split187
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {Λ:Type*} [DecidableEq Λ]

def block190 (blk:ι→Fin a) (D:ι→E) (g:Fin a):Submodule ℂ E:=
  span ℂ (D '' {j | blk j=g})

def Covers190 (blk:ι→Fin a) (nxt:Fin a→Fin a) (D:ι→Λ→ℂ) (u:ι) (b:ℕ):Prop:=
  ∃e:Fin b ↪ Λ,∀i,Pi.single (e i) (1:ℂ) ∈ block190 blk D (blk u) ⊔ block190 blk D (nxt (blk u))

def read190 (e:Fin b ↪ Λ):(Λ→ℂ)→ₗ[ℂ](Fin b→ℂ) where
  toFun:=fun y=>y ∘ e
  map_add':=by intros;rfl
  map_smul':=by intros;rfl

omit [Fintype ι] [DecidableEq ι] in
theorem cover190 (blk:ι→Fin a) (nxt:Fin a→Fin a) (D:ι→Λ→ℂ) (u:ι)
    (v:Covers190 blk nxt D u b):∃φ:(Λ→ℂ)→ₗ[ℂ](Fin b→ℂ),full187 blk nxt u (φ ∘ D):=by
  obtain ⟨e,t⟩:=v
  let φ:=read190 e
  refine ⟨φ,?_⟩
  unfold full187
  have on (i:Fin b):φ (Pi.single (e i) (1:ℂ))=Pi.single i 1:=by
    funext j
    change (Pi.single (e i) (1:ℂ):Λ→ℂ) (e j)=_
    simp [Pi.single_apply,e.injective.eq_iff]
  rw [Set.image_comp,Set.image_comp,← Submodule.map_span,← Submodule.map_span,←Submodule.map_sup]
  rw [eq_top_iff]
  intro y _
  have r:y=∑i,y i • Pi.single i (1:ℂ):=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [r]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact ⟨_,t i,on i⟩

#print axioms cover190
end
end RectangularH3.U2Jan
