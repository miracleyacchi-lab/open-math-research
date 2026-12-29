import Rays938
namespace RectangularH3.Join914.Shift
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas MvPolynomial _root_.RectangularH3.Join914.Odd
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 13700000
set_option maxRecDepth 128000
variable {a b c r s v w p:ℕ} (B:Shift a b c r s v w)
def joined (z:xyLabel a b r→ℂ) (l m:Fin v):
    Matrix (Row a b w l ⊕ Row a b w m) (J a b c r (PointPair B.G.K)) ℂ:=
  Sum.elim (B.family z l) (B.family z m)
theorem separate (z:xyLabel a b r→ℂ) {l m:Fin v} (ne:l≠m)
    (f:Row a b w l→ℂ) (g:Row a b w m→ℂ)
    (eq:∀ j,(∑ i,f i*B.family z l i j)+(∑ i,g i*B.family z m i j)=0):
    B.D.project.Kernel z (.inl l) f:=by
  intro j
  by_cases t:B.D.project.tag j=.inl l
  · have u:B.D.project.tag j≠.inl m:=by rw [t];exact fun e=>ne (Sum.inl.inj e)
    have a:=eq (B.liftColumn j)
    simpa only [B.columns,B.D.project.localOnly z (.inl m) _ j u,mul_zero,Finset.sum_const_zero,
      add_zero] using a
  simp only [B.D.project.localOnly z (.inl l) _ j t,mul_zero,Finset.sum_const_zero]

theorem joinSur {l m:Fin v} (ne:l≠m) (atM:m=B.buddy l)
    (hi:B.G.paired (B.home m)=1) (fr:balance a b r s p)
    (tl:Atlas.nArc B.D.z (.inl l)=p) (th:Atlas.nArc B.D.z (.inl m)=p)
    {S K:Fin r} {i:Fin s}
    (low:Private B.D l false S (B.G.u (B.home l)) (B.G.v (B.home l)) K i)
    (high:Private B.D m true S (B.G.u (B.home l)) (B.G.v (B.home l)) K i):
    ∃ z:xyLabel a b r→ℂ,Function.Surjective (B.joined z l m).mulVec:=by
  let U:=B.G.u (B.home l)
  let V:=B.G.v (B.home l)
  obtain ⟨y,x,t⟩:=concurrent low high fr tl th
  let z:=rewire y S U V K
  refine ⟨z,Outside.dualSur _ ?_⟩
  intro H H0
  let f:=fun i=>H (.inl i)
  let g:=fun i=>H (.inr i)
  have eq (j):(∑ i,f i*B.family z l i j)+(∑ i,g i*B.family z m i j)=0:=by
    have y:=H0 j
    rw [Fintype.sum_sum_type] at y
    exact y
  have a:=B.separate z ne f g eq
  have b:=B.separate z ne.symm g f (fun j=>by rw [add_comm];exact eq j)
  have bb:=transfer high (z:=y) b
  have e:B.G.mate (B.home l)=B.home m:=(B.follow l).trans (congrArg B.home atM.symm)
  have both:=B.G.shared (B.home l) (by rw [e];exact hi)
  rw [e] at both
  have q:=B.bridges z ne f g both.1 eq
  change seenAt z (Block.slice g (0:Fin 2)) U V=0 at bb
  rw [bb,add_zero] at q
  have u:f=0:=x f a q
  have t':=B.bridges z ne f g both.2 eq
  rw [u] at t'
  have zz:seenAt z (Block.slice (0:Row _ _ w l→ℂ) (0:Fin 2)) V U=0:=by
    simp [seenAt,Block.slice,Outside.ev]
  rw [zz,zero_add] at t'
  have d:g=0:=t g b t'
  funext k
  rcases k with k|k
  · exact congrFun u k
  exact congrFun d k
#print axioms joinSur
end
end RectangularH3.Join914.Shift
