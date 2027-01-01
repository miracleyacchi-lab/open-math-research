import U2Split175
import DuetU2.GenericReceiver
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

def family176 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ) {κ:Type*} (pt:κ→ι) (toG:κ→Fin a)
    (w:κ→ι→ℂ) (g:Fin a):Set (Fin b→Fin c→ℂ):=
  {x|∃t,blk t=g ∧ ∃γ,x=tens (y t) γ} ∪
  {x|∃t,(blk t=g ∨ nxt (blk t)=g) ∧ ∃β,x=tens β (z t)} ∪
  {x|∃t,x=tens (y t) (z t)} ∪
  {x|∃k,toG k=g ∧ x=tens (route174 lc uo vsc dst v y (pt k) (w k) g) (z (pt k))}

theorem routed176 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ)
    (hdist:∀j u,j≠u→blk j=blk u→(lc j≠lc u ∨ uo j≠uo u))
    (hdst:∀j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (hF:∀u,span ℂ (y '' {j|blk j=blk u}) ⊔ span ℂ (y '' {t|blk t=nxt (blk u)})=⊤)
    {κ:Type*} [Fintype κ] (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ)
    (inB:∀k j,w k j≠0→blk j=blk (pt k))
    (off:∀k j,w k j≠0→v j=0)
    (same:∀k j,w k j≠0→lc j=lc (pt k)→v (pt k)=0)
    (cross:∀k,∑ j,w k j • y j ∈ span ℂ (y '' {t|blk t=nxt (blk (pt k))}))
    (kill:∀k g,g≠toG k→ route174 lc uo vsc dst v y (pt k) (w k) g ∈ span ℂ (y '' {t|blk t=g}))
    (hcomp:∀g,span ℂ (family176 blk nxt lc uo vsc dst v y z pt toG w g)=⊤):
    ComplexSpanD a b c (Fintype.card ι):=by
  classical
  let UY : Fin a → Submodule ℂ (Fin b → ℂ) := fun g => span ℂ (y '' {t | blk t = g})
  let UZ : Fin a → Submodule ℂ (Fin c → ℂ) := fun g =>
    span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g})
  refine routed175 (K := fun g => finrank ℂ ((Fin b → ℂ) ⧸ UY g))
    (ℓ := fun g => finrank ℂ ((Fin c → ℂ) ⧸ UZ g)) blk nxt lc uo vsc dst v y z
    (fun g => quotMat (UY g)) (fun g => quotMat (UZ g)) (fun g => quotMat_surjective _)
    (fun g y' h => (quotMat_mulVec_eq_zero _ _).mp h) (fun g z' h => (quotMat_mulVec_eq_zero _ _).mp h)
    hdist hdst hF pt toG w inB off same cross
    (fun k g ne=> (quotMat_mulVec_eq_zero _ _).mpr (kill k g ne)) (fun g => ?_)
  set L := PQ (quotMat (UY g)) (quotMat (UZ g))
  have hL : Function.Surjective L := PQ_surjective _ _ (quotMat_surjective _) (quotMat_surjective _)
  have hmap := congrArg (Submodule.map L) (hcomp g)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr hL, Submodule.map_span] at hmap
  rw [eq_top_iff, ← hmap, span_le]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ((⟨t, ht, γ, rfl⟩ | ⟨t, ht, β, rfl⟩) | ⟨t, rfl⟩) | ⟨k, hk, rfl⟩
  · have : (quotMat (UY g)).mulVec (y t) = 0 :=
      (quotMat_mulVec_eq_zero _ _).mpr (subset_span ⟨t, ht, rfl⟩)
    simp only [L, PQ_tens, this, tens_zero_left]; exact zero_mem _
  · have : (quotMat (UZ g)).mulVec (z t) = 0 := by
      rw [quotMat_mulVec_eq_zero]
      rcases ht with ht | ht
      · exact mem_sup_left (subset_span ⟨t, ht, rfl⟩)
      · exact mem_sup_right (subset_span ⟨t, ht, rfl⟩)
    simp only [L, PQ_tens, this, tens_zero_right]; exact zero_mem _
  · simp only [L, PQ_tens]
    exact subset_span (Or.inl ⟨t, rfl⟩)
  · simp only [L, PQ_tens]
    exact subset_span (Or.inr ⟨k, hk, rfl⟩)


#print axioms routed176
end
end RectangularH3.U2Jan
