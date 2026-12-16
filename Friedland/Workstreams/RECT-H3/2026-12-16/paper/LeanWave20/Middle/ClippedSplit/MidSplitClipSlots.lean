import MidSplitClipTest
import MidMaskOrder
import PacketOverlay

namespace RectangularH3.Packet.SplitClip
open Mask
noncomputable section
variable {e k m h t d M H T D n y u v : ℕ}

abbrev Pair (m M : ℕ) := Fin m ⊕ Fin M
def pairLoc (ht : h+t≤m) (he : m≤e) (hH : H≤M) (hE : M≤e) :
    Pair m M → Fin e := Sum.elim (leftSlot ht he) (rightSlot hH hE)
def raw (h t d H T D y : ℕ) : Pair m M ⊕ Fin n → ℕ :=
  Sum.elim (Sum.elim (fun i => quota h t d i.val false)
    (fun i => quota H T D i.val true)) (fun _ => y)


theorem locData (hl : validLoc n e u v = true) (i : Fin n) :
    digit u i.val < e ∧ digit v (digit u i.val) = i.val := by
  simpa only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] using
    Atlas.every_ok hl i.val i.isLt

def locAux (hl : validLoc n e u v = true) : Fin n ↪ Fin e where
  toFun i := ⟨digit u i.val,(locData hl i).1⟩
  inj' i j eq := Fin.ext <| (locData hl i).2.symm.trans <|
    (congrArg (fun z : Fin e => digit v z.val) eq).trans (locData hl j).2

theorem aux_on (hl : validLoc n e u v = true) (i : Fin n) :
    auxWidth n y u v (locAux hl i).val=y+1 := by
  have hi := (locData hl i).2
  change auxWidth n y u v (digit u i.val)=y+1
  simp only [auxWidth,hi,beq_self_eq_true,Bool.and_true]
  rw [if_pos (Nat.blt_eq.mpr i.isLt)]

def bothLoc (ht : h+t≤m) (he : m≤e) (hH : H≤M) (hE : M≤e)
    (hl : validLoc n e u v = true) : Pair m M ⊕ Fin n → Fin e :=
  Sum.elim (pairLoc ht he hH hE) (locAux hl)

def way : Pair m M ⊕ Fin n → Fin 3 :=
  Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2)

theorem way_inj_at (ht : h+t≤m) (he : m≤e) (hH : H≤M) (hE : M≤e)
    (hl : validLoc n e u v = true) {i j : Pair m M ⊕ Fin n}
    (hpos : bothLoc ht he hH hE hl i = bothLoc ht he hH hE hl j)
    (hq : way i = way j) : i=j := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j
  · exact congrArg (Sum.inl ∘ Sum.inl) (Mask.left_inj ht he hpos)
  · cases hq
  · cases hq
  · cases hq
  · exact congrArg (Sum.inl ∘ Sum.inr) (Mask.right_inj hH hE hpos)
  · cases hq
  · cases hq
  · cases hq
  exact congrArg Sum.inr ((locAux hl).injective hpos)

def weight (k e h t d H T D y u v : ℕ) : Pair m M ⊕ Fin n → ℕ :=
  Sum.elim
    (Sum.elim (fun i => leftCredit k e m h t d M H T D n y u v i.val)
      (fun i => rightCredit k e m h t d M H T D n y u v i.val))
    (fun i => auxCredit k e m h t d M H T D n y u v i.val)

def cap (k l r n : ℕ) (q : Fin 3) : Nat :=
  if q.val=0 then firstRoom k l r n else
  if q.val=1 then secondRoom k l r n else lastRoom k l r n

theorem rooms (hk : 3≤k) (l r n : ℕ) :
    (0<l → 0<firstRoom k l r n) ∧ firstRoom k l r n≤l ∧
    (0<r → 0<secondRoom k l r n) ∧ secondRoom k l r n≤r ∧
    (0<n → 0<lastRoom k l r n) ∧ lastRoom k l r n≤n ∧
    firstRoom k l r n + secondRoom k l r n + lastRoom k l r n≤k := by
  let L := firstRoom k l r n
  let R := secondRoom k l r n
  let B := lastRoom k l r n
  have hr : min r 1 ≤ 1 := min_le_right _ _
  have hn : min n 1 ≤ 1 := min_le_right _ _
  have hL' : L ≤ k-min r 1-min n 1 := min_le_right _ _
  have hR' : R ≤ k-L-min n 1 := min_le_right _ _
  have hB' : B ≤ k-L-R := min_le_right _ _
  have hLL : L≤l := min_le_left _ _
  have hRR : R≤r := min_le_left _ _
  have hBB : B≤n := min_le_left _ _
  have hpL (h : 0<l) : 0<L := by
    change 0<min l (k-min r 1-min n 1)
    exact lt_min h (by omega)
  have hpR (h : 0<r) : 0<R := by
    change 0<min r (k-L-min n 1)
    have hr' : min r 1 = 1 := min_eq_right h
    exact lt_min h (by omega)
  have hpB (h : 0<n) : 0<B := by
    change 0<min n (k-L-R)
    have hn' : min n 1 = 1 := min_eq_right h
    exact lt_min h (by omega)
  exact ⟨hpL,hLL,hpR,hRR,hpB,hBB,by omega⟩

theorem point (hk : 3≤k) (hd : h+t≤d) (ht : h+t≤m) (he : m≤e)
    (hT : H+T≤M) (hH : H≤M) (hE : M≤e) (hl : validLoc n e u v = true)
    (i : Pair m M ⊕ Fin n) :
    let z := (bothLoc ht he hH hE hl i).val
    let w := weight k e h t d H T D y u v i
    w+1=cap k (Clip.sizeL m h t d z) (Clip.sizeR M H T D (e-1-z))
      (auxWidth n y u v z) (way i) ∧
      w≤raw h t d H T D y i := by
  rcases i with (i|i)|i
  · let z := Clip.posL m h t i.val
    let l := Clip.sizeL m h t d z
    let r := Clip.sizeR M H T D (e-1-z)
    let a := auxWidth n y u v z
    change firstRoom k l r a - 1 + 1 = firstRoom k l r a ∧
      firstRoom k l r a - 1 ≤ quota h t d i.val false
    have hq : quota h t d i.val false + 1 = l := left_cost hd ht he i
    obtain ⟨hp,hm,_⟩ := rooms hk l r a
    omega
  · let z := e-1-Clip.posR M H i.val
    let l := Clip.sizeL m h t d z
    let r := Clip.sizeR M H T D (e-1-z)
    let a := auxWidth n y u v z
    change secondRoom k l r a - 1 + 1 = secondRoom k l r a ∧
      secondRoom k l r a - 1 ≤ quota H T D i.val true
    have hq : quota H T D i.val true + 1 = r := right_cost hT hH hE i
    obtain ⟨_,_,hp,hm,_⟩ := rooms hk l r a
    omega
  · let z := digit u i.val
    let l := Clip.sizeL m h t d z
    let r := Clip.sizeR M H T D (e-1-z)
    let a := auxWidth n y u v z
    change lastRoom k l r a - 1 + 1 = lastRoom k l r a ∧
      lastRoom k l r a - 1 ≤ y
    have hq : a=y+1 := aux_on hl i
    obtain ⟨_,_,_,_,hp,hm,_⟩ := rooms hk l r a
    omega

theorem load_bound (hk : 3≤k) (hd : h+t≤d) (ht : h+t≤m) (he : m≤e)
    (hT : H+T≤M) (hH : H≤M) (hE : M≤e) (hl : validLoc n e u v = true)
    (z : Fin e) :
    load (bothLoc ht he hH hE hl) (weight k e h t d H T D y u v) z ≤ k := by
  let I := {x : Pair m M ⊕ Fin n // bothLoc ht he hH hE hl x = z}
  let f : I → Fin 3 := fun x => way x.val
  let l := Clip.sizeL m h t d z.val
  let r := Clip.sizeR M H T D (e-1-z.val)
  let a := auxWidth n y u v z.val
  have fi : Function.Injective f := fun x y h => Subtype.ext
    (way_inj_at ht he hH hE hl (x.property.trans y.property.symm) h)
  have fw (x : I) : weight k e h t d H T D y u v x.val + 1 ≤ cap k l r a (f x) := by
    have hx := (point (D:=D) (y:=y) hk hd ht he hT hH hE hl x.val).1
    rw [x.property] at hx
    exact hx.le
  calc
    load (bothLoc ht he hH hE hl) (weight k e h t d H T D y u v) z ≤ ∑ x : I, cap k l r a (f x) :=
      Finset.sum_le_sum (fun x _ => fw x)
    _ = ∑ j ∈ Finset.univ.image f, cap k l r a j := (Finset.sum_image fi.injOn).symm
    _ ≤ ∑ j, cap k l r a j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; omega)
    _ ≤ k := by
      rw [Fin.sum_univ_three]
      change firstRoom k l r a + secondRoom k l r a + lastRoom k l r a ≤ k
      exact (rooms hk l r a).2.2.2.2.2.2

#print axioms load_bound
end
end RectangularH3.Packet.SplitClip
