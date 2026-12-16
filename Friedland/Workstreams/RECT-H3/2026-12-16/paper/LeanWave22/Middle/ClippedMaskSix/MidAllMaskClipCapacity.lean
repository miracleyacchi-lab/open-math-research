import MidAllMaskClipArithmetic
import MidAllMaskReceiver
import MidClipSlots

namespace RectangularH3.Packet.AllMaskClip
open AllMask
noncomputable section
variable {e k m d q U V M D Q u v : ℕ}

def weight (k d q U V D Q u v : ℕ) : Both m M → ℕ :=
  Sum.elim (fun i => leftCredit k m d q U V M D Q u v i.val)
    (fun i => rightCredit k m d q U V M D Q u v i.val)

theorem rooms_left (hk : 2≤k) {l r : ℕ} (hl : 0<l) :
    0<Clip.roomL k l r ∧ Clip.roomL k l r ≤ l := by
  have hr : min r 1≤1 := min_le_right _ _
  exact ⟨lt_min hl (by omega),min_le_left _ _⟩

theorem rooms_right (hk : 2≤k) {l r : ℕ} (hr : 0<r) :
    0<Clip.roomR k l r ∧ Clip.roomR k l r ≤ r := by
  have hL : Clip.roomL k l r≤k-min r 1 := min_le_right _ _
  rw [min_eq_right hr] at hL
  exact ⟨lt_min hr (by omega),min_le_left _ _⟩

theorem clipped (hk : 2≤k) (hL : valid m e U V = true) (hR : valid M e u v = true)
    (x : Both m M) :
    let z := (slots hL hR x).val
    let l := AllMask.load m d q U V z false
    let r := AllMask.load M D Q u v z true
    let w := weight k d q U V D Q u v x
    w+1 = Clip.cap k l r (Mask.side x) ∧ w ≤ budget d q D Q x := by
  rcases x with i|i
  · let z := digit U i.val
    let l := AllMask.load m d q U V z false
    let r := AllMask.load M D Q u v z true
    change Clip.roomL k l r - 1 + 1 = Clip.roomL k l r ∧
      Clip.roomL k l r - 1 ≤ width d q i.val false
    have hl : l=width d q i.val false+1 := shown hL i false
    have h := rooms_left (r:=r) hk (by omega : 0<l)
    omega
  let z := digit u i.val
  let l := AllMask.load m d q U V z false
  let r := AllMask.load M D Q u v z true
  change Clip.roomR k l r - 1 + 1 = Clip.roomR k l r ∧
    Clip.roomR k l r - 1 ≤ width D Q i.val true
  have hr : r=width D Q i.val true+1 := shown hR i true
  have h := rooms_right (l:=l) hk (by omega : 0<r)
  omega

theorem capacity (hk : 2≤k) (hL : valid m e U V = true) (hR : valid M e u v = true)
    (z : Fin e) :
    Packet.load (slots hL hR) (weight k d q U V D Q u v) z ≤ k := by
  let I := {x : Both m M // slots hL hR x = z}
  let f : I → Bool := fun x => Mask.side x.val
  let C := Clip.cap k (AllMask.load m d q U V z.val false) (AllMask.load M D Q u v z.val true)
  have fi : Function.Injective f := fun x y he => Subtype.ext
    (slot_inj hL hR (x.property.trans y.property.symm) he)
  have fw (x : I) : weight k d q U V D Q u v x.val+1 ≤ C (f x) := by
    have h := (clipped (d:=d) (q:=q) (D:=D) (Q:=Q) hk hL hR x.val).1
    rw [x.property] at h
    exact h.le
  calc
    Packet.load (slots hL hR) (weight k d q U V D Q u v) z ≤ ∑ x : I, C (f x) :=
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
end RectangularH3.Packet.AllMaskClip
