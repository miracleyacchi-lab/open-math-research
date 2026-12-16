import OrbitZipSound29
import OrbitMixedRev32

/-! Move zero-anchor zipped right inverses into the free-orbit API. All
weights are literal; only bound equalities of index functions are needed.
This permits different exact arithmetic layouts at different characters. -/
namespace RectangularH3.OrbitFixed28.Five.Packed

variable {a b c n s rev : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero n]
variable {l : Layout} {d : Data} {h : Fin n}

theorem free_zip_of_sparse (ha : a ≤ n) (hp : 0<s) (hr : s ≤ 12)
    (hc : sparse rev l d a b c s 0 n h.val = true) :
    HasBlock (weightA a n) (picked l.B b n) (picked l.C c n) s h F := by
  apply (Anchor.Rev32.free_iff _ _ _ _ _).mp
  have hp' := good_zip (rev:=rev) (l:=l) (d:=d) (s:=s) (f:=0) (h:=h) ha hp hr hc
  have empty (m w : ℕ) [NeZero m] : picked w 0 m = (Fin.elim0 : Fin 0 → Fin m) := by
    funext i
    exact Fin.elim0 i
  rw [empty,empty,empty] at hp'
  exact hp'

theorem mixed_zip_of_sparse (ha : a ≤ n) (hp : 0<s) (hr : s ≤ 12)
    (hB : picked l.B b n = weightB a b n) (hC : picked l.C c n = weightC a b c n)
    (hc : sparse rev l d a b c s 0 n h.val = true) :
    HasBlock (weightA a n) (weightB a b n) (weightC a b c n) s h F := by
  rw [← hB,← hC]
  exact free_zip_of_sparse (h:=h) ha hp hr hc

#print axioms free_zip_of_sparse
#print axioms mixed_zip_of_sparse
end RectangularH3.OrbitFixed28.Five.Packed
