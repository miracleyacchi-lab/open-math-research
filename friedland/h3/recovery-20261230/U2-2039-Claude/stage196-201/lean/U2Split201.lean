import U2Split200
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
variable {I J:Type}

def avail201 (blk:ι→Fin a) (tag:ι→Fin 3) (D:ι→Fin K→ℂ) (t:ι):=
  span ℂ (D '' {j|blk t=blk j ∧ tag t=tag j})

theorem realize201 (blk:ι→Fin a) (tag:ι→Fin 3) (D:ι→Fin K→ℂ) (t:ι) (v:Fin K→ℂ)
    (e:v∈avail201 blk tag D t):
    ∃w:ι→ℂ,(∀i,w i≠0→blk t=blk i ∧ tag t=tag i) ∧ (∑i,w i • D i)=v:=by
  unfold avail201 at e
  induction e using Submodule.span_induction with
  | mem v h=>
    obtain ⟨i,hi,rfl⟩:=h
    refine ⟨Pi.single i 1,fun j hj=>?_,by simp [Pi.single_apply,ite_smul]⟩
    by_cases he:j=i
    · rwa [he]
    simp [he] at hj
  | zero=>exact ⟨0,fun _ h=>(h rfl).elim,by simp⟩
  | add x y _ _ hx hy=>
    obtain ⟨u,h1,h2⟩:=hx
    obtain ⟨v,h3,h4⟩:=hy
    refine ⟨u+v,fun i h=>?_,by simp only [Pi.add_apply,add_smul,sum_add_distrib,h2,h4]⟩
    by_cases e:u i=0
    · exact h3 i (by simpa [e] using h)
    exact h1 i e
  | smul r x _ hx=>
    obtain ⟨u,h1,h2⟩:=hx
    refine ⟨r • u,fun i h=>h1 i (fun e=>h (by simp [e])),?_⟩
    rw [←h2,Finset.smul_sum]
    simp only [Pi.smul_apply,smul_smul,smul_eq_mul]

theorem alter201 [Fintype J] (S:Matrix ι ι ℂ) (hs:Sparse183 blk tag S) (nz:S.det≠0)
    (D:ι→Fin K→ℂ) (ord:J↪ι) (R:J→Fin K→ℂ) (T:J→Fin l→ℂ)
    (L:Submodule ℂ (Tx82 K l)) (ok:∀j,R j∈avail201 blk tag D (ord j))
    (top:L ⊔ span ℂ (Set.range (fun j=>tensor (R j) (T j)))=⊤):
    ∃C:Matrix ι ι ℂ,Sparse183 blk tag C ∧ C.det≠0 ∧ L ⊔ ord200 D ord T C=⊤ ∧
      ∀i,(∀j,ord j≠i)→C i=S i:=by
  choose w good ev using fun j=>realize201 blk tag D (ord j) (R j) (ok j)
  obtain ⟨u,hit,keep⟩:=patch106 (V:=fun _=>ι→ℂ) ord w S
  let M:Matrix ι ι ℂ:=Matrix.of u
  have hm:Sparse183 blk tag M:=by
    intro i
    by_cases e:∃j,ord j=i
    · obtain ⟨j,rfl⟩:=e
      change ∀k,u (ord j) k≠0→_
      rw [hit]
      exact good j
    change ∀k,u i k≠0→_
    rw [keep _ (not_exists.mp e)]
    exact hs i
  have o:∀j,move183 M D (ord j)=R j:=by
    intro j
    change (∑i,u (ord j) i • D i)=_
    rw [hit,ev]
  have init:L ⊔ ord200 D ord T M=⊤:=by simpa only [ord200,o] using top
  obtain ⟨C,hc,n,h,fix⟩:=regular200 hm hs nz D ord T L init
  exact ⟨C,hc,n,h,fun i he=>(fix i (keep i he)).trans (keep i he)⟩

#print axioms alter201
end
end RectangularH3.U2Jan
