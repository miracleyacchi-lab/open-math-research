import OrbitFreeRev32
import OrbitBinary28

/-! Compute the single reversal center of each mixed-radix factor
symbolically, without a scan through the axis coordinates. -/
namespace RectangularH3.OrbitFixed28.Anchor.Rev32

variable {a b c s n : ℕ} [NeZero n]
variable {h k : Fin n}
variable {F : Type*} [CommSemiring F]

def center (t m n : ℕ) [NeZero n] : Fin n :=
  ⟨(t*(m-1))%n,Nat.mod_lt _ (NeZero.pos n)⟩

theorem revA (i : Fin a) : weightA a n i.rev + weightA a n i = center 1 a n := by
  apply Fin.ext
  change (i.rev.val % n + i.val % n) % n = (1*(a-1))%n
  rw [← Nat.add_mod,one_mul,show i.rev.val + i.val = a-1 by simp only [Fin.val_rev]; omega]

theorem revB (a : ℕ) (j : Fin b) :
    weightB a b n j.rev + weightB a b n j = center a b n := by
  apply Fin.ext
  change ((a*j.rev.val)%n + (a*j.val)%n)%n = (a*(b-1))%n
  rw [← Nat.add_mod,← Nat.mul_add,
    show j.rev.val + j.val = b-1 by simp only [Fin.val_rev]; omega]

theorem revC (a b : ℕ) (l : Fin c) :
    weightC a b c n l.rev + weightC a b c n l = center (a*b) c n :=
  revB (a*b) l

theorem reverseMixed (hk : k+h = center 1 a n+(center a b n+center (a*b) c n))
    (ok : HasBlock (weightA a n) (weightB a b n) (weightC a b c n) s k F) :
    HasBlock (weightA a n) (weightB a b n) (weightC a b c n) s h F :=
  reverseFree revA (revB a) (revC a b) hk ok

#print axioms reverseMixed
end RectangularH3.OrbitFixed28.Anchor.Rev32
