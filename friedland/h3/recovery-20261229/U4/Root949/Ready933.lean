import Read932
namespace RectangularH3.Join914.Odd
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas Shared155
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 96000
variable {a b c r s v p w n : ℕ}
open Block
variable {D:Atlas s v w c r} {m:Fin v} {h:Bool} {S U V K:Fin r} {i:Fin s}
    {A:Layout s a} {B:Layout s b} {f:Point D.z (.inl m)→Fin (a-2*s-4)}
    {g:Point D.z (.inl m)→Fin (b-2*s-4)} {W:Fin n→Vec a b}
    {z:xyLabel a b r→ℂ} {F:Row a b (Sum.inl (β:=Fin w) m)→ℂ}
def Safe (D:Atlas s v w c r) (m:Fin v) (h:Bool) (U V:Fin r) (z:xyLabel a b r→ℂ):Prop:=
    ∀ F:Row a b (Sum.inl (β:=Fin w) m)→ℂ,D.project.Kernel z (.inl m) F →
      debt h z (slice F (0:Fin 2)) U V=0 → F=0
theorem ready (pr:Private D m h S U V K i) (fr:balance a b r s p)
    (total:Atlas.nArc D.z (.inl m)=p):
    ∃ z:xyLabel a b r→ℂ,Safe D m h U V (rewire z S U V K):=by
  have ha:=fr.2.1
  have ab:=fr.2.2.1
  let A:Layout s a:=layout (by omega)
  let B:Layout s b:=layout (by omega)
  obtain ⟨n,eq,f,g,W,kill⟩:=solved (Z:=D.z) (x:=.inl m) fr total h i A B
  obtain ⟨z,cl⟩:=color pr A B f g W eq
  refine ⟨z,?_⟩
  intro F e due
  have free (k:Fin 2) (j:Fin n):ev (slice F k) (W j).1 (W j).2=0:=by
    obtain ⟨l,t⟩:=cl.out j
    rw [←t]
    exact e.radial _ _
  obtain ⟨x,y⟩:=kill _ _ (killEquations cl e due) (free 0) (free 1)
  funext ⟨k,l,j⟩
  change Fin 2 at k
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact congrFun (congrFun x l) j
  exact congrFun (congrFun y l) j

open MvPolynomial
theorem anchorZero (e:D.project.Kernel z (.inl m) F) (i:Fin s) (V:Fin r):
    seenAt z (slice F (0:Fin 2)) (D.seat (.inl m) (0:Fin 2) i) V=0:=by
  let L:=D.seat (.inl m) (0:Fin 2) i
  let k:Fin (width (Sum.inl (β:=Fin w) m)):=(0:Fin 2)
  have ray (l:Fin (width (Sum.inl (β:=Fin w) m))) :
      constantCoeff (D.project.src L (D.project.base ⟨.inl m,l⟩))=if k=l then 1 else 0:=
    D.startRay _ _ _ _
  have eq (j:Fin b):∑ x:Fin a,slice F (0:Fin 2) x j * colX z L x=0:=by
    have t:=e (.inl (L,.inr (.inl j)))
    simp only [Fintype.sum_prod_type,mat,Block.layer,Matrix.map_apply,ray,
      apply_ite (eval z),map_zero,map_mul,eval_X,eval_C,mul_ite,mul_zero,mul_one,
      ←Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at t
    exact t
  change ev _ (colX z L) (colY z V)=0
  unfold ev
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [←show (0:ℂ)*colY z V j=0 from zero_mul _,←eq j,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem transfer (pr:Private D m true S U V K i)
    (e:D.project.Kernel (rewire z S U V K) (.inl m) F):
    seenAt (rewire z S U V K) (slice F (0:Fin 2)) U V=0:=by
  have t:=e.radial S (0:Fin 2)
  have y:=anchorZero e i V
  rw [←pr.k rfl] at y
  change ev _ (readAt (rewire z S U V K) S).1 (readAt (rewire z S U V K) S).2=0 at t
  rw [replaceAt,evPlus] at t
  unfold seenAt at y ⊢
  rw [keep z _ pr.sk.symm,keep z _ pr.sv.symm] at y
  rw [keep z _ pr.su.symm,keep z _ pr.sv.symm]
  simpa only [y,add_zero] using t
#print axioms ready
#print axioms transfer
#check MvPolynomial.eval₂Hom
#check MvPolynomial.eval₂Hom_X'
#check MvPolynomial.induction_on
#check Matrix.dotProduct_mulVec
end
end RectangularH3.Join914.Odd
