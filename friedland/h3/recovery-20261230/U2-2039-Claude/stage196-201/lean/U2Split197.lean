import U2Split196
import U2Assign103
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
variable {P h:ℕ}

theorem mask197 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ) (e:Fin P↪ι)
    (w:Fin P→ℂ) (r:ι) (ok:∀i,blk (e i)=blk r ∧ tag (e i)=tag r)
    (row:∀t,(∑i,w i*C (e i) t)=if r=t then 1 else 0) (t:ι):
    mask183 blk tag C r t=C.det * put102 e w t:=by
  have test:∀j,(∑i,put102 e w i*C i j)=if r=j then 1 else 0:=by
    intro j
    rw [pair102 e w (fun i=>C i j),row]
  rw [mask183]
  split
  · exact (adj103 C _ r test t).symm
  next f=>
    have off:put102 e w t=0:=by
      change (∑i,if e i=t then w i else 0)=0
      apply sum_eq_zero
      intro i _
      apply if_neg
      rintro rfl
      exact f (ok i)
    rw [off,mul_zero]

theorem draw197 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (u:ι) (k:κ)
    (e:Fin P↪ι) (w:Fin P→ℂ) (r:ι)
    (nz:C.det≠0) (pos:pt k=u) (reg:tag u≠2) (dest:toG k=g)
    (ok:∀i,blk (e i)=blk r ∧ tag (e i)=tag r)
    (side:(p k=r ∧ tag (q k)≠tag u) ∨ (q k=r ∧ tag (p k)≠tag u))
    (row:∀t,(∑i,w i*C (e i) t)=if r=t then 1 else 0):
    ∃v∈weights196 blk tag pt p q toG g C u,∀t,tag t=tag u→v t=put102 e w t:=by
  refine ⟨C.det⁻¹ • pair184 blk tag C (p k) (q k),
    Submodule.smul_mem _ _ (subset_span ⟨k,pos,reg,dest,rfl⟩),fun t ht=>?_⟩
  have hr:=mask197 blk tag C e w r ok row t
  simp only [Pi.smul_apply,smul_eq_mul,pair184]
  rcases side with ⟨ep,hn⟩|⟨eq,hn⟩
  · have off:mask183 blk tag C (q k) t=0:=by simp [mask183,ht,Ne.symm hn]
    rw [off,ep,add_zero,hr,inv_mul_cancel_left₀ nz]
  have off:mask183 blk tag C (p k) t=0:=by simp [mask183,ht,Ne.symm hn]
  rw [off,eq,zero_add,hr,inv_mul_cancel_left₀ nz]

#print axioms draw197
end
end RectangularH3.U2Jan
