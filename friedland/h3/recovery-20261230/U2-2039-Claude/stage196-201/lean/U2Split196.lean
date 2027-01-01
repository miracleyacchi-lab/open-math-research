import U2Split191
import U2Receive99
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 45000
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}

def weights196 (blk:ι→Fin a) (tag:ι→Fin 3) (pt p q:κ→ι) (toG:κ→Fin a)
    (g:Fin a) (C:Matrix ι ι ℂ) (u:ι):Submodule ℂ (ι→ℂ):=
  span ℂ {w|∃k,pt k=u ∧ tag u≠2 ∧ toG k=g ∧ w=pair184 blk tag C (p k) (q k)}

theorem normal196 :
    space99 (level181 ∘ tag) uo vsc (out181 tag blk A B) g Y Z
      (weights196 blk tag pt p q toG g C) ≤ short191 blk tag A B uo vsc pt p q toG g Y Z C:=by
  apply span_le.mpr
  rintro _ (⟨t,rfl⟩|⟨u,dst,w,hw,rfl⟩)
  · exact subset_span (.inl ⟨t,rfl⟩)
  let L:=(tensL1 (Z u)).comp (jvecL (level181 ∘ tag) uo vsc Y u)
  let S:=short191 blk tag A B uo vsc pt p q toG g Y Z C
  have sm:weights196 blk tag pt p q toG g C u≤S.comap L:=by
    apply span_le.mpr
    rintro _ ⟨k,hu,hz,hg,rfl⟩
    apply Submodule.mem_comap.mpr
    apply subset_span
    refine .inr ⟨k,hg,?_⟩
    rw [hu,on174 _ _ _ _ _ _ _ _ _ (by simp [mark181,hz]),if_pos dst.symm]
    rfl
  exact sm hw

theorem extra196 {D:ι→Fin K→ℂ} (k:κ)
    (hk:toG k=g) (mark:tag (pt k)=2) (active:g=A (blk (pt k)) ∨ g=B (blk (pt k)))
    (hp:tag (p k)=0) (hq:tag (q k)=1)
    (h:Sparse183 blk tag C) (nz:C.det≠0):
    tens (D (q k)-D (p k)) (Z (pt k)) ∈
      short191 blk tag A B uo vsc pt p q toG g (move183 C D) Z C:=by
  let w:=pair184 blk tag C (p k) (q k)
  have side:∀j,w j≠0→(level181 ∘ tag) j≠(level181 ∘ tag) (pt k):=by
    intro j e eq
    have t:tag j=2:=(inject181 eq).trans mark
    simp [w,pair184,mask183,t,hp,hq] at e
  obtain ⟨r,s⟩:=line184 blk tag C h D (p k) (q k) hp hq
  suffices f:C.det • tens (D (q k)-D (p k)) (Z (pt k))∈
      short191 blk tag A B uo vsc pt p q toG g (move183 C D) Z C by
    have t:=Submodule.smul_mem _ C.det⁻¹ f
    rwa [smul_smul,inv_mul_cancel₀ nz,one_smul] at t
  apply subset_span
  refine .inr ⟨k,hk,?_⟩
  rw [special174 _ _ _ _ _ _ _ _ _ side,special181 _ _ _ _ mark,s,r,←smul_sub]
  simp only [mark181,if_pos mark,if_pos active,one_smul]
  exact (map_smul (tensL1 (Z (pt k))) C.det (D (q k)-D (p k))).symm

#print axioms normal196
#print axioms extra196
end
end RectangularH3.U2Jan
