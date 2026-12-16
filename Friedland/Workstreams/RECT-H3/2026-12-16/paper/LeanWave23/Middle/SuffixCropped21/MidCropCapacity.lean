import MidAllMaskClipCapacity
import MidCropArithmetic

namespace RectangularH3.Packet.Crop
open AllMask
noncomputable section
variable {e k m d q A U V M D Q B u v : ℕ}

def weight (k d q A U V D Q B u v : ℕ) : Both m M → ℕ :=
  Sum.elim (fun i => leftCredit k m d q A U V M D Q B u v i.val)
    (fun i => rightCredit k m d q A U V M D Q B u v i.val)

theorem shownCrop (h : valid m e U V = true) (i : Fin m) (s : Bool) :
    load m d q A U V (SplitClip.locAux h i).val s = width d q (i.val+A) s+1 := by
  have hi := (SplitClip.locData h i).2
  change digit V (digit U i.val) = i.val at hi
  change load m d q A U V (digit U i.val) s = _
  simp only [load,hi,beq_self_eq_true,Bool.and_true]
  rw [if_pos (Nat.blt_eq.mpr i.isLt)]

theorem clipped (hk : 2≤k) (hL : valid m e U V = true) (hR : valid M e u v = true)
    (x : Both m M) :
    let z := (slots hL hR x).val
    let l := load m d q A U V z false
    let r := load M D Q B u v z true
    let w := weight k d q A U V D Q B u v x
    w+1 = Clip.cap k l r (Mask.side x) ∧ w ≤ Sum.elim (fun i : Fin m => width d q (i.val+A) false)
      (fun i : Fin M => width D Q (i.val+B) true) x := by
  rcases x with i|i
  · let z := digit U i.val
    let l := load m d q A U V z false
    let r := load M D Q B u v z true
    change Clip.roomL k l r - 1 + 1 = Clip.roomL k l r ∧
      Clip.roomL k l r - 1 ≤ width d q (i.val+A) false
    have hl : l=width d q (i.val+A) false+1 := shownCrop hL i false
    have h := AllMaskClip.rooms_left (r:=r) hk (by omega : 0<l)
    omega
  let z := digit u i.val
  let l := load m d q A U V z false
  let r := load M D Q B u v z true
  change Clip.roomR k l r - 1 + 1 = Clip.roomR k l r ∧
    Clip.roomR k l r - 1 ≤ width D Q (i.val+B) true
  have hr : r=width D Q (i.val+B) true+1 := shownCrop hR i true
  have h := AllMaskClip.rooms_right (l:=l) hk (by omega : 0<r)
  omega

theorem capacity (hk : 2≤k) (hL : valid m e U V = true) (hR : valid M e u v = true)
    (z : Fin e) :
    Packet.load (slots hL hR) (weight k d q A U V D Q B u v) z ≤ k := by
  let I := {x : Both m M // slots hL hR x = z}
  let f : I → Bool := fun x => Mask.side x.val
  let C := Clip.cap k (load m d q A U V z.val false) (load M D Q B u v z.val true)
  have fi : Function.Injective f := fun x y he => Subtype.ext
    (slot_inj hL hR (x.property.trans y.property.symm) he)
  have fw (x : I) : weight k d q A U V D Q B u v x.val+1 ≤ C (f x) := by
    have h := (clipped (d:=d) (q:=q) (A:=A) (D:=D) (Q:=Q) (B:=B) hk hL hR x.val).1
    rw [x.property] at h
    exact h.le
  calc
    Packet.load (slots hL hR) (weight k d q A U V D Q B u v) z ≤ ∑ x : I, C (f x) :=
      Finset.sum_le_sum (fun x _ => fw x)
    _ = ∑ b ∈ Finset.univ.image f, C b := (Finset.sum_image fi.injOn).symm
    _ ≤ ∑ b, C b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intros; omega)
    _ ≤ k := by
      simp only [Fintype.sum_bool,C,Clip.cap,Bool.false_eq_true,if_false,if_true]
      rw [Nat.add_comm]
      exact Clip.cap_le _ _ _

end
#print axioms clipped
#print axioms capacity
end RectangularH3.Packet.Crop
