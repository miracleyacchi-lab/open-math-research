import U2Split213
import U2Split216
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
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

def Friendly217 {M:Type} (rows:M→Λ→ℂ) (r:M↪Λ):Prop:=
  ∀i,Label216 (rows i) (r i) ∨
    ∃z,Mixed216 (rows i) (r i) z ∧ ∀j,r j=z→Label216 (rows j) (r j)

theorem Friendly217.linear {M:Type} [Fintype M] [DecidableEq M] {rows:M→Λ→ℂ} {r:M↪Λ}
    (v:Friendly217 rows r):Free212 rows:=by
  apply Two214.free (p:=r)
  apply pivot216 rows r (fun i=>¬ Label216 (rows i) (r i)) (fun _ h=>not_not.mp h)
  intro i h
  obtain ⟨z,eq,next⟩:=(v i).resolve_left h
  exact ⟨z,eq,fun j hj he=>hj (next j he)⟩

theorem Wires211.finish [Fintype I] [DecidableEq I] [Fintype J]
    (c₀:Wires211 blk nxt A B tag pt p q toG D g e f d d' m w G ord free slots)
    (r:Index212 n P Q s z I↪Λ) (lin:Friendly217 (view212 D idt e f G free) r)
    (size:b=n+K) (fit:c=Nat.card (zset193 blk nxt g)+(m+2))
    (basis:∀i,Reach215 blk D g (idt i))
    (hp:h+1≤P) (hq:h'+1≤Q) (cond:Cond95 P h Q h' K m s z slots):
    Ready204 b c blk nxt A B tag pt p q toG D g:=
  c₀.ready lin.linear size fit basis hp hq cond

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
theorem cover217 (u:ι) (e:Fin b↪Λ)
    (tot:∀i,Reach215 blk D (blk u) (e i) ∨ Reach215 blk D (nxt (blk u)) (e i)):
    Covers190 blk nxt D u b:=by
  refine ⟨e,fun i=>?_⟩
  rcases tot i with v|v
  · exact mem_sup_left v
  exact mem_sup_right v

#print axioms Wires211.finish
end
end RectangularH3.U2Jan
