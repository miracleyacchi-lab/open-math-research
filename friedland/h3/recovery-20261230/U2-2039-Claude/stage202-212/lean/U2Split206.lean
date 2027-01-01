import U2Split183
import U2Place106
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
variable {P Q:ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem fill206 {O:Type} (e:Fin P↪ι) (f:Fin Q↪ι) (off:∀i j,e i≠f j)
    (u:Fin P→O) (v:Fin Q→O) (init:ι→O):
    ∃w:ι→O,(∀i,w (e i)=u i) ∧ (∀j,w (f j)=v j) ∧
       ∀t,(∀i,e i≠t)→(∀j,f j≠t)→w t=init t:=by
  obtain ⟨w,h,z⟩:=patch106 (V:=fun _=>O) f v init
  obtain ⟨x,g,y⟩:=patch106 (V:=fun _=>O) e u w
  exact ⟨x,g,fun j=>(y _ (fun i=>off i j)).trans (h j),fun t i j=>(y t i).trans (z t j)⟩

theorem kill206 (C:Matrix ι ι ℂ) (e:Fin P↪ι) (U V:Matrix (Fin P) (Fin P) ℂ)
    (eq:U*V=1) (h:∀i,C (e i)=putRows103 e V i) (x:ι→ℂ) (hx:C.mulVec x=0):
    ∀i,x (e i)=0:=by
  have v:V.mulVec (x ∘ e)=0:=by
    funext i
    have s:=congrFun hx (e i)
    change (∑k,C (e i) k*x k)=0 at s
    rw [h,putRows103,pair102] at s
    exact s
  have z:U.mulVec (V.mulVec (x ∘ e))=0:=by rw [v,Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec,eq,Matrix.one_mulVec] at z
  exact fun i=>congrFun z i

omit [Fintype ι] in
theorem supported206 (e:Fin P↪ι) (U:Matrix (Fin P) (Fin P) ℂ)
    (hb:∀i j,blk (e i)=blk (e j)) (ht:∀i j,tag (e i)=tag (e j))
    (i:Fin P) (t:ι) (v:putRows103 e U i t≠0):blk (e i)=blk t ∧ tag (e i)=tag t:=by
  by_cases he:∃j,e j=t
  · obtain ⟨j,rfl⟩:=he
    exact ⟨hb i j,ht i j⟩
  exact (v (show (∑j,if e j=t then U i j else 0)=0 from
    sum_eq_zero (fun j _=>if_neg (not_exists.mp he j)))).elim

#print axioms kill206
end
end RectangularH3.U2Jan
