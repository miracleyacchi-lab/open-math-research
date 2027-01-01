import U2Split171
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

def star173 (lc:ι→ℂ) (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) : Fin b→ℂ:=
  ∑j, (-(w j/(lc j-lc u))) • y j

theorem entry173 (blk:ι→Fin a) (lc uo vsc:ι→ℂ) (dst:ι→Fin a)
    (v:ι→Fin a→ℂ) (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ)
    (hdst:∀ j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (u:ι) (w:ι→ℂ) (hw:∀j,w j≠0→blk j=blk u) (off:∀j,w j≠0→v j=0):
    limit171 lc uo v (fun t=>vsc t • ev (dst t)) y z (wmJ u w)=
      t3 (dst u) (jvec lc uo vsc y u w) (z u)+
      fun i=>v u i.1*(star173 lc y u w i.2.1*z u i.2.2):=by
  funext i
  simp only [limit171,Pi.add_apply]
  rw [lim0_wmJ blk lc uo vsc dst y z hdst u w hw]
  apply congrArg (fun x : ℂ=>t3 (dst u) (jvec lc uo vsc y u w) (z u) i+x)
  rw [Fintype.sum_prod_type,sum_eq_single u]
  · unfold star173
    rw [Finset.sum_apply,sum_mul,mul_sum]
    refine sum_congr rfl (fun j _=>?_)
    by_cases e:j=u
    · simp [pair1,e]
    by_cases zero:w j=0
    · simp [pair1,wmJ,e,zero]
    simp only [pair1,wmJ,e,if_false,if_true,off j zero,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro u' _ h
    simp [pair1,wmJ,h]
  simp

theorem zero173 (lc uo vsc:ι→ℂ) (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ)
    (star:∀j,w j≠0→lc j≠lc u):jvec lc uo vsc y u w=0:=by
  unfold jvec
  refine Finset.sum_eq_zero (fun j _=>?_)
  by_cases h:w j=0
  · simp [h]
  simp [star j h]

#print axioms entry173
#print axioms zero173
end
end RectangularH3.U2Jan
