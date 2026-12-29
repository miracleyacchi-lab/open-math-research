import Cells927
namespace RectangularH3.Join914.Odd
open Backwards107 Backwards107.U1AllOwner Backwards107.U1AllOwner.Pair61 V24Central.Paired70 Outside Outside.Batch Outside.Batch.Atlas Shared155
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 96000
variable {a b c r s v p w n : ℕ}
variable {T:Type} (A:Layout s a) (B:Layout s b)
def addOne {I:Type} (D:Frame.Restr (Fin a) (Fin b) I)
    (x y:Fin a) (z:Fin b): Frame.Restr (Fin a) (Fin b) (Option I) where
  toFun F
    | none=>F x z+F y z
    | some i=>D F i
  map_add' F G:=by
    funext i
    cases i <;> simp [add_add_add_comm]
  map_smul' t F:=by
    funext i
    cases i <;> simp [mul_add]

theorem addSur {I:Type} {X:Unit→Fin a} {Y:Unit→Fin b} {P:Fin a→Prop} {Q:Fin b→Prop}
    (D:Frame.Restr (Fin a) (Fin b) I) (x y:Fin a) (z:Fin b)
    (sur:Function.Surjective (restricted X Y P Q D))
    (L:Fin a→Fin b→ℂ) (mem:L∈interior X Y P Q) (zero:D L=0) (one:L x z+L y z=1):
    Function.Surjective (restricted X Y P Q (addOne D x y z)):=by
  intro t
  obtain ⟨u,h⟩:=sur (fun i=>t (some i))
  let w:=t none-(u.val x z+u.val y z)
  refine ⟨u+w•(⟨L,mem⟩:interior X Y P Q),?_⟩
  change D u.val=_ at h
  change addOne D x y z (u.val+w•L)=t
  rw [map_add,map_smul]
  funext i
  cases i with
  | none =>
    change u.val x z+u.val y z+w*(L x z+L y z)=t none
    rw [one,mul_one]
    exact add_sub_cancel _ _
  | some i=>
    change D u.val i+w*D L i=t _
    simp only [h,zero,Pi.zero_apply,mul_zero,add_zero]

def fstD (h:Bool) (f:T→Fin (a-2*s-4)) (g:T→Fin (b-2*s-4)):=
  readCells (place A f (fun i=>(front h i).1) 1) (place B g (fun i=>(front h i).2) 1)
def sndD (h:Bool) (f:T→Fin (a-2*s-4)) (g:T→Fin (b-2*s-4)) (k:Fin a):=
  addOne (readCells (place A f (fun i=>(back h i).1) 0) (place B g (fun i=>(back h i).2) 0))
    (extra A 0) k (extra B 1)
theorem passFirst [Fintype T] (h:Bool) {f:T→Fin (a-2*s-4)} {g:T→Fin (b-2*s-4)}
    (fg:Function.Injective (fun i=>(f i,g i))):
    let d:=pads (pad A) (pad B)
    Function.Surjective (restricted d.a d.b d.p d.q (fstD A B h f g)):=by
  exact Shared155.onto _ (Shared155.independent (clearSpace A B fg (inject h).1 one_ne_zero))
theorem passSecond [Fintype T] (h:Bool) {f:T→Fin (a-2*s-4)} {g:T→Fin (b-2*s-4)}
    (fg:Function.Injective (fun i=>(f i,g i))) {k:Fin a} (ne:k≠extra A 0):
    let d:=pads (pad A) (pad B)
    Function.Surjective (restricted d.a d.b d.P d.Q (sndD A B h f g k)):=by
  let L:Fin a→Fin b→ℂ:=fun i j=>if i=extra A 0 ∧ j=extra B 1 then 1 else 0
  refine addSur _ _ _ _ (Shared155.onto _ (Shared155.independent
    (clearSpace A B fg (inject h).2.1 zero_ne_one))) L ?_ ?_ (by simp [L,ne])
  · intro i j bad
    apply if_neg
    rintro ⟨rfl,rfl⟩
    change _∈Set.range (pos (pad A) 1) ∨ _∈Set.range (pos (pad B) 1) ∨
      (∃_:Unit,pad A none=extra A 0) ∨ (∃_:Unit,pad B none=extra B 1) at bad
    simp [Set.mem_range,pad,pos,extra] at bad
  funext i
  change L (place A f (fun i=>(back h i).1) 0 i) (place B g (fun i=>(back h i).2) 0 i)=0
  rcases i with i|i|i
  · simp [L,place,extra,rest]
  · apply if_neg
    simp only [place,extra,Equiv.apply_eq_iff_eq,Sum.inr.injEq,Sum.inl.injEq]
    exact fun e=>(inject h).2.2 i |>.1 (Prod.ext e.1 e.2)
  simp [L,place,extra,pad,pos]
#print axioms passSecond
end
end RectangularH3.Join914.Odd
