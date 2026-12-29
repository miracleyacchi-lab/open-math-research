import Paint931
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
theorem evPlus (M:Mat (Fin a) (Fin b)) (x y:Fin a→ℂ) (t:Fin b→ℂ):
    ev M (x+y) t=ev M x t+ev M y t:=by
  simp [ev,add_mul,Finset.sum_add_distrib]

def seenAt (z:xyLabel a b r→ℂ) (M:Mat (Fin a) (Fin b)) (u v:Fin r):=
    ev M (readAt z u).1 (readAt z v).2
def debt (h:Bool) (z:xyLabel a b r→ℂ) (M:Mat (Fin a) (Fin b)) (U V:Fin r):=
    if h then seenAt z M V U else seenAt z M U V

theorem frontZeros (M:Mat (Fin a) (Fin b)) (cl:Colors D m h S U V K i A B f g W z)
    (diag:∀ t,seenAt z M t t=0) (own:∀ y,M (pos (pad A) 0 i) y=0)
    (due:debt h z M U V=0):
    ∀ t:Fin (nF h),M (extra A (front h t).1) (extra B (front h t).2)=0:=by
  have u0:=diag U
  have v0:=diag V
  have k0:=diag K
  have sp:=diag S
  simp only [debt,seenAt,cl.atU,cl.atV,cl.atK,cl.atS,stamp,unitVec,evPlus,ev_single] at u0 v0 k0 sp due
  cases h
  · simp only [key,Bool.false_eq_true,if_false] at sp due k0
    have kv:=by simpa only [due,zero_add] using sp
    intro t
    have mt:t.val<5:=t.isLt
    simp only [front,Bool.false_eq_true,if_false]
    split_ifs <;> first | exact u0 | exact v0 | exact k0 | exact due | exact kv
  simp only [key,if_true,own,add_zero] at sp due
  intro t
  simp only [front,if_true]
  split_ifs <;> first | exact u0 | exact v0 | exact sp | exact due

theorem backZeros (M:Mat (Fin a) (Fin b)) (cl:Colors D m h S U V K i A B f g W z)
    (diag:∀ t,seenAt z M t t=0):
    (∀ t:Fin (nS h),M (extra A (back h t).1) (extra B (back h t).2)=0) ∧
    M (extra A 0) (extra B 1)+M (key A i h) (extra B 1)=0:=by
  have u0:=diag U
  have v0:=diag V
  have k0:=diag K
  have sp:=diag S
  simp only [seenAt,cl.atU,cl.atV,cl.atK,cl.atS,stamp,unitVec,evPlus,ev_single] at u0 v0 k0 sp
  refine ⟨?_,sp⟩
  intro t
  cases h
  · simp only [key,Bool.false_eq_true,if_false] at k0
    simp only [back]
    split_ifs <;> first | exact u0 | exact v0 | exact k0
  have mt:t.val<2:=t.isLt
  simp only [back]
  split_ifs <;> first | exact u0 | exact v0 | omega

theorem killEquations (cl:Colors D m h S U V K i A B f g W z)
    (e:D.project.Kernel z (.inl m) F)
    (due:debt h z (slice F (0:Fin 2)) U V=0):
    (pads (pad A) (pad B)).Pass (fstD A B h (f ∘ u) (g ∘ j))
      (sndD A B h f g (key A i h)) 1 (slice F (0:Fin 2),slice F (1:Fin 2)):=by
  have own (k:Fin 2) (l:Fin s): readAt z (D.seat (.inl m) k l)=
      unitVec (pos (pad A) k l) (pos (pad B) k l):=cl.atD (some (k,l))
  have anchor (l k:Fin 2) (t:Fin s):
      slice F l (pos (pad A) k t) (pos (pad B) k t)=0:=Atlas.radial e l (own k t)
  have arms (k:Fin 2) (x:Fin a) (y:Fin b):
      x∈Set.range (pos (pad A) k) ∨ y∈Set.range (pos (pad B) k) → slice F k x y=0:=by
    rintro (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact (Atlas.clear e (own k t)).1 y
    exact (Atlas.clear e (own k t)).2 x
  have di (k:Fin 2) (t:Fin r):seenAt z (slice F k) t t=0:=e.radial t k
  have first:=frontZeros _ cl (di 0) (fun y=>arms 0 _ y (.inl ⟨i,rfl⟩)) due
  have second:=backZeros _ cl (di 1)
  refine ⟨?_,?_,arms 0,arms 1,Atlas.radial e (0:Fin 2) (cl.atD none),?_,?_⟩
  · funext t
    rcases t with t|t|t
    · have sq:=Atlas.crossing e t
      rw [cl.atG,cl.atG] at sq
      exact (ev_single (slice F (0:Fin 2)) (rest A (f (u t))) (rest B (g (j t)))).symm.trans sq
    · exact first t
    exact anchor 0 1 t
  · funext t
    rcases t with _|t|t|t
    · exact second.2
    · exact Atlas.radial e (1:Fin 2) (cl.atG t)
    · exact second.1 t
    exact anchor 1 0 t
  · intro y
    have t:=e.row (D.hub m) (pad A none) (congrArg Prod.fst (cl.atD none)) y
    change (∑ k:Fin 2,slice F k (pad A none) y *
      MvPolynomial.constantCoeff (D.project.src (D.hub m) (D.project.base ⟨.inl m,k⟩)))=0 at t
    simpa only [Fin.sum_univ_two,D.hubRay,mul_one,one_mul,pads] using t
  intro y
  have t:=e.col (D.hub m) (pad B none) (congrArg Prod.snd (cl.atD none)) y
  change (∑ k:Fin 2,slice F k y (pad B none) *
    MvPolynomial.constantCoeff (D.project.src (D.hub m) (D.project.base ⟨.inl m,k⟩)))=0 at t
  simpa only [Fin.sum_univ_two,D.hubRay,mul_one,one_mul,pads] using t
#print axioms killEquations
end
end RectangularH3.Join914.Odd
