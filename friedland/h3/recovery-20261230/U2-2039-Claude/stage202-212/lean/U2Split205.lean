import U2Split204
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

def Can205 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a)
    (P h Q h' K m s z:ℕ) (e:Fin n↪Λ) (slots:J→Finset I):Prop:=
  ∀(U:Pack77 P h K (m+2) ℂ) (V:Pack77 Q h' K (m+2) ℂ) (extra:Extra91 s z→Fin K→ℂ) (y:I→Fin K→ℂ),
   U.Proper→V.Proper→
    ∃(Y:Λ→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ) (ord:J↪ι) (u v:ι→ℂ),
      (∀i,Y (e i)=0) ∧ Dist204 blk tag u ∧
      Layout203 blk nxt A B tag u v pt p q toG g (expand194 Y ∘ D) Z C U V extra ord y slots

theorem ready205 [DecidableEq I] [Fintype I] [Fintype J] (e:Fin n↪Λ) (slots:J→Finset I)
    (size:b=n+K) (fit:c=Nat.card (zset193 blk nxt g)+(m+2))
    (basis:∀i,Pi.single (e i) (1:ℂ)∈block190 blk D g) (hp:h+1≤P) (hq:h'+1≤Q)
    (cond:Cond95 P h Q h' K m s z slots)
    (make:Can205 blk nxt A B tag pt p q toG D g P h Q h' K m s z e slots):
    Ready204 b c blk nxt A B tag pt p q toG D g:=by
  obtain ⟨U,V,extra,y,R,T,hU,hV,ok,top⟩:=eq84_96 hp hq slots cond
  obtain ⟨Y,Z,C,ord,u,v,zero,dist,layout⟩:=make U V extra y hU hV
  refine ⟨u,v,dist,fun u' v' hu hv=>?_⟩
  obtain ⟨M,W,sp,nz,w0,full⟩:=(layout.parameters hu hv).full ok top
  exact ⟨n,K,m+2,e,Y,M,W,size,fit,basis,zero,sp,nz,w0,full⟩

#print axioms ready205
end
end RectangularH3.U2Jan
