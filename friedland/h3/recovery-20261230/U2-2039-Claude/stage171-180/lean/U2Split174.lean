import U2Split173
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 45000
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

def route174 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) (g:Fin a):Fin b→ℂ:=
  ev (dst u) g • jvec lc uo vsc y u w + v u g • star173 lc y u w

theorem on174 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) (g:Fin a)
    (normal:v u=0):route174 lc uo vsc dst v y u w g=
      if g=dst u then jvec lc uo vsc y u w else 0:=by
  by_cases e:g=dst u <;>simp [route174,ev,normal,e]

theorem special174 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) (g:Fin a)
    (star:∀j,w j≠0→lc j≠lc u):
    route174 lc uo vsc dst v y u w g=v u g • star173 lc y u w:=by
  rw [route174,zero173 _ _ _ _ _ _ star,smul_zero,zero_add]

theorem routePi174 {K ℓ:Fin a→ℕ} (blk:ι→Fin a) (lc uo vsc:ι→ℂ) (dst:ι→Fin a)
    (v:ι→Fin a→ℂ) (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ)
    (hdst:∀ j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (u:ι) (w:ι→ℂ) (hw:∀j,w j≠0→blk j=blk u) (off:∀j,w j≠0→v j=0)
    (P:∀g,Matrix (Fin (K g)) (Fin b) ℂ) (Q:∀g,Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (g:Fin a):
    PiQ P Q (limit171 lc uo v (fun t=>vsc t • ev (dst t)) y z (wmJ u w)) g=
      tens ((P g).mulVec (route174 lc uo vsc dst v y u w g)) ((Q g).mulVec (z u)):=by
  have eq:limit171 lc uo v (fun t=>vsc t • ev (dst t)) y z (wmJ u w)=
      fun i=>route174 lc uo vsc dst v y u w i.1 i.2.1*z u i.2.2:=by
    rw [entry173 blk lc uo vsc dst v y z hdst u w hw off]
    funext i
    simp only [Pi.add_apply,t3,route174,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  funext k l
  simp only [PiQ,LinearMap.coe_mk,AddHom.coe_mk,tens,Matrix.mulVec,dotProduct]
  rw [Fintype.sum_mul_sum]
  exact sum_congr rfl (fun _ _=>sum_congr rfl (fun _ _=>by ring))

#print axioms routePi174
end
end RectangularH3.U2Jan
