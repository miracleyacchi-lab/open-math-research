import U2Split209
import U2Split202
import U2Split194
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
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [Fintype Λ] {D:ι→Λ→ℂ}

structure Star210 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a)
    (m:ℕ) (w:Extra91 s z→ι) (G:Extra91 s z→Λ→ℂ):Prop where
  star:∀i,tag (w i)=2
  safe:∀i,blk (w i)≠g ∧ nxt (blk (w i))≠g
  agree:∀i j,w i=w j→dir91 m i=dir91 m j
  mode:∀i,G i=D (w i) ∨ ∃k,toG k=g ∧ pt k=w i ∧
    (g=A (blk (w i)) ∨ g=B (blk (w i))) ∧ tag (p k)=0 ∧ tag (q k)=1 ∧
    G i=D (q k)-D (p k)

variable {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
theorem Star210.base (c:Star210 blk nxt A B tag pt p q toG D g m w G):
    ∃Z:ι→Fin (m+2)→ℂ,(∀i,Z (w i)=Pi.single (dir91 m i) 1) ∧
      ∀t,blk t=g ∨ nxt (blk t)=g→Z t=0:=by
  classical
  let Z:ι→Fin (m+2)→ℂ:=fun t=>if h:∃i,w i=t then Pi.single (dir91 m h.choose) 1 else 0
  refine ⟨Z,fun i=>?_,fun t ht=>?_⟩
  · have e:∃j,w j=w i:=⟨i,rfl⟩
    unfold Z
    rw [dif_pos e,c.agree _ i e.choose_spec]
  have ne:¬∃i,w i=t:=by
    rintro ⟨i,rfl⟩
    exact ht.elim (c.safe i).1 (c.safe i).2
  exact dif_neg ne

theorem Star210.realize (c:Star210 blk nxt A B tag pt p q toG D g m w G)
    (Y:Λ→Fin K→ℂ) (extra:Extra91 s z→Fin K→ℂ)
    (row:∀t,tag t=2→C t=Pi.single t 1) (hz:∀i,Z' (w i)=Pi.single (dir91 m i) 1)
    (hv:∀i,expand194 Y (G i)=extra i) (i:Extra91 s z):
    Marked202 blk tag A B pt p q toG g (expand194 Y ∘ D) Z' C extra i:=by
  have e:=hv i
  rcases c.mode i with plain|⟨k,kt,kp,act,hp,hq,diff⟩
  · refine .inl ⟨w i,c.star i,?_,hz i⟩
    rw [plain] at e
    simp [move183,row _ (c.star i),Pi.single_apply,ite_smul,e]
  rw [diff,map_sub] at e
  refine .inr ⟨k,kt,by rw [kp,c.star],by rw [kp];exact act,hp,hq,e,by rw [kp,hz]⟩

#print axioms Star210.realize
end
end RectangularH3.U2Jan
