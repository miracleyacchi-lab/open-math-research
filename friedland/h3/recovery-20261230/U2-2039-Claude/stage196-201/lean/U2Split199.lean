import U2Split198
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
variable {m P h Q h' s z:ℕ} {J:Type} {Z':ι→Fin (m+2)→ℂ}

def Arg199 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (D:ι→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (i:Extra91 s z):Prop:=
  (∃u,move183 C D u=extra i ∧ Z u=Pi.single (dir91 m i) 1) ∨
  (∃k,toG k=g ∧ tag (pt k)=2 ∧ (g=A (blk (pt k)) ∨ g=B (blk (pt k))) ∧
    tag (p k)=0 ∧ tag (q k)=1 ∧ D (q k)-D (p k)=extra i ∧ Z (pt k)=Pi.single (dir91 m i) 1)

theorem add199 {D:ι→Fin K→ℂ} {extra:Extra91 s z→Fin K→ℂ} {i:Extra91 s z}
    (h:Sparse183 blk tag C) (nz:C.det≠0)
    (v:Arg199 blk tag A B pt p q toG g D Z' C extra i):
    newColumn91 m extra i ∈ short191 blk tag A B uo vsc pt p q toG g (move183 C D) Z' C:=by
  change tens (extra i) (Pi.single (dir91 m i) 1) ∈ _
  rcases v with ⟨u,h1,h2⟩|⟨k,dest,mark,act,hp,hq,h1,h2⟩
  · rw [←h1,←h2]
    exact subset_span (.inl ⟨u,rfl⟩)
  rw [←h1,←h2]
  exact extra196 k dest mark act hp hq h nz

structure Fits199 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a) (uo vsc:ι→ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (D:ι→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ)
    (U:Pack77 P h K (m+2) ℂ) (V:Pack77 Q h' K (m+2) ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (R:J→Fin K→ℂ) (T:J→Fin (m+2)→ℂ):Prop where
  one:∃e r,Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C U e r
  two:∃e r,Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C V e r
  stars:∀i,Arg199 blk tag A B pt p q toG g D Z C extra i
  ordinary:∀j,∃t,move183 C D t=R j ∧ Z t=T j

theorem Fits199.full {D:ι→Fin K→ℂ} {U:Pack77 P h K (m+2) ℂ} {V:Pack77 Q h' K (m+2) ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {R:J→Fin K→ℂ} {T:J→Fin (m+2)→ℂ}
    (fit:Fits199 blk tag A B uo vsc pt p q toG g D Z' C U V extra R T)
    (sp:Sparse183 blk tag C) (nz:C.det≠0)
    (top:added91 U V extra ⊔ span ℂ (Set.range (fun j=>tensor (R j) (T j)))=⊤):
    short191 blk tag A B uo vsc pt p q toG g (move183 C D) Z' C=⊤:=by
  obtain ⟨⟨_,_,left⟩,⟨_,_,right⟩,stars,ord⟩:=fit
  rw [eq_top_iff,←top]
  refine sup_le (sup_le (sup_le (left.embed nz) (right.embed nz)) (span_le.mpr ?_)) (span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact add199 sp nz (stars i)
  rintro _ ⟨j,rfl⟩
  obtain ⟨t,hy,hz⟩:=ord j
  change tens (R j) (T j)∈_
  rw [←hy,←hz]
  exact subset_span (.inl ⟨t,rfl⟩)

#print axioms Fits199.full
end
end RectangularH3.U2Jan
