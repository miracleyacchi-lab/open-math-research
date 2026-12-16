import MidCropCapacity
import MidCropSupply

/-! Both actual masked row injections are shortened, never replaced by
an abstract derivative count. Every reserved evaluation retains at least one
actual product row. The common placement uses no abstract count. -/
namespace RectangularH3.Packet.Crop
open AllMask
open Duo
noncomputable section
variable {a b c r m d q A U V M D Q B u v s p : ℕ}
  {g : Fin a} {j : Fin m → Fin r} {j' : Fin M → Fin r}
  {L : Layout a r} {G G' : Bool → Fin a}

theorem receive {o : Fin s → Fin r} {z : Fin p → Fin r}
    (hinj : Function.Injective (Sum.elim o (Sum.elim z (Sum.elim j j'))))
    (ho : ∀ i, L.owner (o i)=g) (hz : ∀ i l, L.owner (z l)=L.owner (z i))
    (hf : ∀ i, L.dest (z i)=g)
    (hs : Crop.Supply L b c d q G j) (hs' : Crop.Supply L b c D Q G' j')
    (hg : G false=g) (hg' : G' true=g)
    (hpos : 0<c) (hw : recv b c r s p m d q A U V M D Q B u v = true) :
    Nonempty (Placement L b c g) := by
  simp only [recv,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hw
  obtain ⟨ha,hb,hc,hr,hk,hpL,hpR,hL,hR,hroom⟩ := hw
  choose f hf' using fun x : Fin (m-A) => hs.rows false A hpL x
  choose f' hg'₁ using fun x : Fin (M-B) => hs'.rows true B hpR x
  let jL := j ∘ cut A
  let jR := j' ∘ cut B
  have hcuts : Function.Injective (Sum.elim o (Sum.elim z (Sum.elim jL jR))) := by
    have hi := (show Function.Injective (id : Fin s → Fin s) from Function.injective_id).sumMap
      ((show Function.Injective (id : Fin p → Fin p) from Function.injective_id).sumMap
        ((cut_inj (m:=m) A).sumMap (cut_inj (m:=M) B)))
    intro x y he
    apply hi
    apply hinj
    rcases x with _|_|_|_ <;> rcases y with _|_|_|_ <;> exact he
  let I : Both (m-A) (M-B) → ℕ :=
    Sum.elim (fun i => width d q (i.val+A) false) (fun i => width D Q (i.val+B) true)
  let W : Both (m-A) (M-B) → ℕ := weight (b-s) d q A U V D Q B u v
  let F : ∀ x : Both (m-A) (M-B), Fin (I x+1) ↪ Both (m-A) (M-B)
    | .inl x => ⟨Sum.inl ∘ f x,Sum.inl_injective.comp (f x).injective⟩
    | .inr x => ⟨Sum.inr ∘ f' x,Sum.inr_injective.comp (f' x).injective⟩
  have pick_bound (x) : W x+1 ≤ I x+1 :=
    Nat.succ_le_succ (clipped (d:=d) (q:=q) (A:=A) (D:=D) (Q:=Q) (B:=B) hk hL hR x).2
  let R (x : Both (m-A) (M-B)) : Fin (W x+1) ↪ Both (m-A) (M-B) :=
    ⟨fun i => F x (i.castLE (pick_bound x)),fun _ _ he =>
      Fin.ext (congrArg (fun i : Fin (I x+1) => i.val) ((F x).injective he))⟩
  have hprev (v l : Fin p) : Allowed L b c g (.inl (z l),.inl (z v)) := by
    have hx := Allowed.full (L:=L) (b:=b) (c:=c) (z v) (z l) (hz v l)
      ((hf l).trans (hf v).symm)
    rw [hf] at hx
    exact hx
  refine overlay L g o z (Sum.elim jL jR) hcuts ho hprev W (slots hL hR) R
    ?_ ?_ (capacity (d:=d) (q:=q) (A:=A) (D:=D) (Q:=Q) (B:=B) hk hL hR)
    hpos ha (by omega) (by omega) hr ?_
  · rintro (x|x) (y|y) h i i' hi
    · exact slot_inj hL hR h rfl
    · have he : Sum.inl (f x (i.castLE (pick_bound (.inl x)))) =
        (Sum.inr (f' y (i'.castLE (pick_bound (.inr y)))) : Both (m-A) (M-B)) := hi
      cases he
    · have he : Sum.inr (f' x (i.castLE (pick_bound (.inr x)))) =
        (Sum.inl (f y (i'.castLE (pick_bound (.inl y)))) : Both (m-A) (M-B)) := hi
      cases he
    exact slot_inj hL hR h rfl
  · rintro (x|x) i
    · have h := hf' x (i.castLE (pick_bound (.inl x)))
      rw [hg] at h
      exact h
    have h := hg'₁ x (i.castLE (pick_bound (.inr x)))
    rw [hg'] at h
    exact h
  have hsum : (∑ x : Both (m-A) (M-B), W x) =
      Mono.total (leftCredit (b-s) (m-A) d q A U V (M-B) D Q B u v) (m-A) +
      Mono.total (rightCredit (b-s) (m-A) d q A U V (M-B) D Q B u v) (M-B) := by
    simp only [W,weight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact congrArg₂ (·+·)
      (Mono.sum_total (leftCredit (b-s) (m-A) d q A U V (M-B) D Q B u v) (m-A))
      (Mono.sum_total (rightCredit (b-s) (m-A) d q A U V (M-B) D Q B u v) (M-B))
  rw [hsum]
  exact hroom

end
#print axioms receive
end RectangularH3.Packet.Crop
