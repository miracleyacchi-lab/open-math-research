import U2Split187
import DuetU2.ReceiverQuot
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {K l:ℕ}

def short191 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a) (uo vsc:ι→ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (Y:ι→Fin K→ℂ) (Z:ι→Fin l→ℂ) (C:Matrix ι ι ℂ):
    Submodule ℂ (Fin K→Fin l→ℂ):=
  span ℂ ({x|∃t,x=tens (Y t) (Z t)} ∪ {x|∃k,toG k=g ∧ x=tens
    (route174 (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B) Y (pt k)
       (pair184 blk tag C (p k) (q k)) g) (Z (pt k))})

theorem route191 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) (g:Fin a) (P:Matrix (Fin K) (Fin b) ℂ):
    P.mulVec (route174 lc uo vsc dst v y u w g)=
      route174 lc uo vsc dst v (P.mulVec ∘ y) u w g:=by
  change P.mulVecLin _=_
  simp only [route174,jvec,star173,map_add,map_smul,map_sum,Function.comp_apply,
    Matrix.mulVecLin_apply]

theorem project191 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a)
    (g:Fin a) (D:ι→Fin b→ℂ) (C:Matrix ι ι ℂ) (z:ι→Fin c→ℂ)
    (P:Matrix (Fin K) (Fin b) ℂ) (Q:Matrix (Fin l) (Fin c) ℂ) (hQ:Function.Surjective Q.mulVec)
    (hPk:∀y',P.mulVec y'=0→y'∈span ℂ (move183 C D '' {t|blk t=g}))
    (hQk:∀z',Q.mulVec z'=0→z'∈span ℂ (z '' {t|blk t=g ∨ nxt (blk t)=g}))
    (full:short191 blk tag A B uo vsc pt p q toG g (P.mulVec ∘ move183 C D) (Q.mulVec ∘ z) C=⊤):
    hit187 blk nxt A B tag uo vsc pt p q toG g D C z:=by
  let y:=move183 C D
  let S:=span ℂ (family176 blk nxt (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B)
    y z pt toG (fun k=>pair184 blk tag C (p k) (q k)) g)
  have hP0:∀ y' γ,P.mulVec y'=0→tens y' γ∈S:=by
    intro y' γ h
    have hle:span ℂ (y '' {t|blk t=g}) ≤ S.comap (tensL1 γ):=by
      rw [span_le]
      rintro _ ⟨t,ht,rfl⟩
      exact subset_span (.inl (.inl (.inl ⟨t,ht,γ,rfl⟩)))
    exact hle (hPk y' h)
  have hQ0:∀ β z',Q.mulVec z'=0→tens β z'∈S:=by
    intro β z' h
    have hle:span ℂ (z '' {t|blk t=g ∨ nxt (blk t)=g}) ≤ S.comap (tensL2 β):=by
      rw [span_le]
      rintro _ ⟨t,ht,rfl⟩
      exact subset_span (.inl (.inl (.inr ⟨t,ht,β,rfl⟩)))
    exact hle (hQk z' h)
  have ker:=ker_PQ_le P Q hQ S hP0 hQ0
  have img:S.map (PQ P Q)=⊤:=by
    rw [eq_top_iff,←full]
    apply span_le.mpr
    rintro _ (⟨t,rfl⟩|⟨k,hk,rfl⟩)
    · exact ⟨tens (y t) (z t),subset_span (.inl (.inr ⟨t,rfl⟩)),PQ_tens _ _ _ _⟩
    let w:=pair184 blk tag C (p k) (q k)
    let v:=route174 (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B) y (pt k) w g
    refine ⟨tens v (z (pt k)),subset_span (.inr ⟨k,hk,rfl⟩),?_⟩
    rw [PQ_tens]
    unfold v
    rw [route191]
    rfl
  have t:=congrArg (Submodule.comap (PQ P Q)) img
  rw [Submodule.comap_map_eq,Submodule.comap_top,sup_eq_left.mpr ker] at t
  exact t

#print axioms project191
end
end RectangularH3.U2Jan
