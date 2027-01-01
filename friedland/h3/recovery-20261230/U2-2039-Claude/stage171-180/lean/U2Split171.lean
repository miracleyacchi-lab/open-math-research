import DuetU2.Receiver
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

def correction171 (lc uo:ι→ℂ) (v:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (p:ι×ι) (i:Fin a × Fin b × Fin c) : ℂ[X] :=
  if lc p.2=lc p.1 then 0 else
  C (w p.1 p.2 * ((v p.2 i.1-v p.1 i.1)*(y p.2 i.2.1*z p.1 i.2.2))) *
    ∏ t ∈ (crossP lc).erase p, facP lc uo t

theorem eval171 (lc uo:ι→ℂ) (v:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (η:ℂ)
    (same:∀u j,w u j≠0→lc j=lc u→v j=v u)
    (good:∀p∈crossP lc,(facP lc uo p).eval η≠0) (i:Fin a × Fin b × Fin c):
    (∑p:ι×ι,correction171 lc uo v y z w p i).eval η=
      (DP lc uo).eval η * ∑p:ι×ι,pair1 (fun t=>lc t+η*uo t) v y z w p.1 p.2 i:=by
  rw [eval_finsetSum,mul_sum]
  refine sum_congr rfl (fun p _=>?_)
  obtain ⟨u,j⟩:=p
  simp only [correction171,pair1]
  by_cases h:lc j=lc u
  · by_cases zero:w u j=0
    · simp [h,zero]
    simp [h,same u j zero h]
  have ne:j≠u:=fun e=>h (congrArg lc e)
  simp only [h,ne,if_false,eval_mul,eval_C]
  have mem:(u,j)∈crossP lc:=by simp [crossP,h]
  have d:(DP lc uo).eval η=(facP lc uo (u,j)).eval η*
      (∏ t ∈ (crossP lc).erase (u,j),facP lc uo t).eval η:=by
    rw [DP,←mul_prod_erase _ _ mem,eval_mul]
  have nz:=good _ mem
  have eq:(facP lc uo (u,j)).eval η=lc j+η*uo j-(lc u+η*uo u):=by simp [facP];ring
  rw [d,←eq]
  field_simp

def affine171 (lc uo:ι→ℂ) (v vv:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (i:Fin a × Fin b × Fin c):ℂ[X]:=
  (∑p:ι×ι,relTerm lc uo vv y z w p i)+(∑p:ι×ι,correction171 lc uo v y z w p i)

def limit171 (lc uo:ι→ℂ) (v vv:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (i:Fin a × Fin b × Fin c):ℂ:=
  lim0 lc uo vv y z w i+∑p:ι×ι,pair1 lc v y z w p.1 p.2 i

theorem zero171 (lc uo:ι→ℂ) (v vv:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ)
    (same:∀u j,w u j≠0→lc j=lc u→v j=v u) (i:Fin a × Fin b × Fin c):
    (affine171 lc uo v vv y z w i).eval 0=
      (DP lc uo).eval 0 * limit171 lc uo v vv y z w i:=by
  have good:∀p∈crossP lc,(facP lc uo p).eval 0≠0:=by
    intro p hp
    simp only [crossP,mem_filter] at hp
    simp [facP,sub_ne_zero.mpr hp.2]
  rw [affine171,eval_add,relTerm_eval0,eval171 _ _ _ _ _ _ _ same good,limit171,mul_add]
  simp

theorem lift171 (lc uo:ι→ℂ) (v vv:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (η:ℂ) (nz:η≠0)
    (same:∀u j,w u j≠0→lc j=lc u→v j=v u)
    (good:∀p∈crossP lc,(facP lc uo p).eval η≠0) (i:Fin a × Fin b × Fin c):
    (affine171 lc uo v vv y z w i).eval η=
      (DP lc uo).eval η * ∑p:ι×ι,pair1 (fun t=>lc t+η*uo t)
        (fun t g=>v t g+η*vv t g) y z w p.1 p.2 i:=by
  rw [affine171,eval_add,relTerm_eval _ _ _ _ _ _ η nz good,
    eval171 _ _ _ _ _ _ _ same good,←mul_add,←sum_add_distrib]
  apply congrArg ((DP lc uo).eval η * ·)
  refine sum_congr rfl (fun p _=>?_)
  unfold pair1
  split <;>ring

#print axioms zero171
#print axioms lift171
end
end RectangularH3.U2Jan
