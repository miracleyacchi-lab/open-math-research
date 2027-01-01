import U2Split206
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

def mono207 (blk:ι→Fin a) (tag:ι→Fin 3) (e:Fin P↪ι):Prop:=
  (∀i j,blk (e i)=blk (e j)) ∧ ∀i j,tag (e i)=tag (e j)

theorem combine207 (blk:ι→Fin a) (tag:ι→Fin 3) (e:Fin P↪ι) (f:Fin Q↪ι)
    (off:∀i j,e i≠f j) (he:mono207 blk tag e) (hf:mono207 blk tag f)
    (R:Matrix (Fin P) (Fin P) ℂ) (S:Matrix (Fin Q) (Fin Q) ℂ) (hr:R.det≠0) (hs:S.det≠0):
    ∃C:Matrix ι ι ℂ,Sparse183 blk tag C ∧ C.det≠0 ∧
       (∀i,C (e i)=putRows103 e R⁻¹ i) ∧ (∀j,C (f j)=putRows103 f S⁻¹ j) ∧
       ∀t,(∀i,e i≠t)→(∀j,f j≠t)→C t=Pi.single t 1:=by
  obtain ⟨w,u,v,z⟩:=fill206 e f off (putRows103 e R⁻¹) (putRows103 f S⁻¹)
    (fun t=>Pi.single t 1)
  let M:Matrix ι ι ℂ:=Matrix.of w
  refine ⟨M,?_,?_,u,v,z⟩
  · intro i j
    change w i j≠0→_
    by_cases i1:∃l,e l=i
    · obtain ⟨l,rfl⟩:=i1
      rw [u]
      exact supported206 e _ he.1 he.2 _ _
    by_cases i2:∃l,f l=i
    · obtain ⟨l,rfl⟩:=i2
      rw [v]
      exact supported206 f _ hf.1 hf.2 _ _
    rw [z i (not_exists.mp i1) (not_exists.mp i2)]
    by_cases eq:j=i
    · simp [eq]
    simp [eq]
  intro bad
  obtain ⟨x,nx,hx⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have a1:=kill206 M e R R⁻¹ (Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hr)) u x hx
  have a2:=kill206 M f S S⁻¹ (Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hs)) v x hx
  apply nx
  funext i
  by_cases i1:∃l,e l=i
  · obtain ⟨l,rfl⟩:=i1
    exact a1 l
  by_cases i2:∃l,f l=i
  · obtain ⟨l,rfl⟩:=i2
    exact a2 l
  have b:=congrFun hx i
  change (∑j,w i j*x j)=0 at b
  rw [z i (not_exists.mp i1) (not_exists.mp i2)] at b
  simpa [Pi.single_apply,ite_mul] using b

#print axioms combine207
end
end RectangularH3.U2Jan
