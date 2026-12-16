import DoubleGate31
import FourMix30

namespace RectangularH3.ShortPencil.Steiner.Directed
open Four.Double
open scoped Nat

theorem two_compressed {a b r p n g h d f u v : ℕ}
    (hab : a≤b) (hp : 3≤p) (hpa : p≤a)
    (ha : a=rows n g h d) (hb : b=cols n g h f)
    (hcost : 2*(a*b)≤2*r+p*L a b)
    (hcost4 : 4*(a*b)+4*pairs g h+2*h≤4*r+count n g h*L a b)
    (hm : u*p+v*count n g h≤r) : GridSpan a b (2*u+4*v) r := by
  classical
  obtain ⟨P,fp,mark,hP,hF⟩ := Hetero.pair_local hp hpa hab hcost
  let : Fintype P := fp
  have hM : u*Fintype.card P+v*Fintype.card (Owner n g h)≤r := by
    rwa [hP,card_owner]
  have hG := Hetero.join_mix hM mark (dir (n:=n) (g:=g) (h:=h)) hF
    (Four.Double.actual_local ha hb hcost4)
  simpa only [Fintype.card_bool,Fintype.card_fin,Nat.mul_comm u 2,Nat.mul_comm v 4] using hG

def compressedCheck (a b c r p q n g h d f : ℕ) : Prop :=
  let z := count n g h
  a≤b ∧ a=rows n g h d ∧ b=cols n g h f ∧ 4*(a*b)+4*pairs g h+2*h≤4*r+z*L a b ∧
    (pairFourCheck a b c r p z ((c%4)/2) (c/4) ∨
     tripleFourCheck a b c r q z ((3*c)%4) ((c-3*((3*c)%4))/4) ∨
     tripleFourCheck a b c r q z ((c-4*(c%3))/3) (c%3))

instance (a b c r p q n g h d f : ℕ) : Decidable (compressedCheck a b c r p q n g h d f) := by
  unfold compressedCheck;infer_instance

theorem compressed_grid {a b c r p q n g h d f : ℕ}
    (hG : compressedCheck a b c r p q n g h d f) : GridSpan a b c r := by
  obtain ⟨hab,ha,hb,hcost4,hG⟩ := hG
  have ht {u v : ℕ} (H : tripleFourCheck a b c r q (count n g h) u v) : GridSpan a b c r := by
    obtain ⟨hq,hqa,hcost,hc,hm⟩ := H
    rw [hc]
    exact three_compressed hab hq hqa ha hb hcost hcost4 hm
  rcases hG with H|H|H
  · obtain ⟨hp,hpa,hcost,hc,hm⟩ := H
    rw [hc]
    exact two_compressed hab hp hpa ha hb hcost hcost4 hm
  · exact ht H
  · exact ht H

def tryHead31 (a b c r z : ℕ) : Prop :=
  let E := a*b-r
  let p := max 3 ((2*E) ⌈/⌉ L a b)
  let q := max 3 ((3*E) ⌈/⌉ L a b)
  let k := (z-a+1)/2
  let n := (z-4*k-7)/4
  compressedCheck a b c r p q n (k/2) (k%2) (a+2*k-z) (b-z)

instance (a b c r z : ℕ) : Decidable (tryHead31 a b c r z) := by unfold tryHead31; infer_instance

def Mixed31 (a b c r : ℕ) : Prop :=
  let z := 4*max 1 (((4*(a*b-r)) ⌈/⌉ L a b)/4)+3
  tryHead31 a b c r z ∨ tryHead31 a b c r (z+4)

instance (a b c r : ℕ) : Decidable (Mixed31 a b c r) := by unfold Mixed31; infer_instance

theorem mixed_grid31 {a b c r : ℕ} (h : Mixed31 a b c r) : GridSpan a b c r := by
  have get {z : ℕ} (H : tryHead31 a b c r z) : GridSpan a b c r := by
    unfold tryHead31 at H
    dsimp only at H
    exact compressed_grid H
  exact Or.elim h get get

#print axioms two_compressed
#print axioms mixed_grid31
end RectangularH3.ShortPencil.Steiner.Directed
