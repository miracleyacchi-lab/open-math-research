import EchoForestRaster39
import EchoForestInverse39
import Mathlib.Algebra.BigOperators.Fin

/-! Only the small square and one response column are required.
Verified natural tallies suffice to certify both over the prime field. -/
namespace RectangularH3.Wide29.Forest39.Raster
noncomputable section
open Matrix
variable {p n : ℕ}

theorem tally_eq (f : ℕ → ℕ) (k : ℕ) : tally f k=∑ u : Fin k, f u.val := by
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [tally,Fin.sum_univ_castSucc,ih]
    rfl

def liftRow (f : ℕ → ℕ) : Fin n → ℤ := fun u => f u.val
def lhs (A : ℕ → ℕ → ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i => liftRow (A i.val)
def rhs (V : ℕ → ℕ → ℕ) : Matrix (Fin n) (Fin n) (ZMod p) := fun i u => V i.val u.val
def aux (n : ℕ) [NeZero n] : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩

theorem read_inverse {A V : ℕ → ℕ → ℕ}
    (h : run n (fun i => inverse p n A V i)=true) :
    rhs (n:=n) V*(lhs A).map (Int.castRingHom (ZMod p))=1 := by
  apply Matrix.ext; intro i u
  have e := congrArg (fun x : ℕ => (x : ZMod p)) (read (read h i) u)
  rw [ZMod.natCast_mod,tally_eq,Nat.cast_sum] at e
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.map_apply,Int.coe_castRingHom,rhs,lhs,liftRow,Int.cast_natCast]
  have z : i.val=u.val ↔ i=u := Fin.val_inj
  simpa only [Nat.cast_mul,z,apply_ite (fun x : ℕ => (x : ZMod p)),
    Nat.cast_one,Nat.cast_zero] using e

theorem read_seen [NeZero n] [Fact p.Prime] {V : ℕ → ℕ → ℕ} {f : ℕ → ℕ}
    (h : seen p n V f) :
    applyRow (liftRow f) (fun i : Fin n => rhs (p:=p) V i (aux n))≠0 := by
  intro t
  have g : (tally (fun w => f w * V w (n-1)) n : ZMod p)=0 := by
    rw [tally_eq,Nat.cast_sum]
    simpa only [applyRow,liftRow,rhs,aux,Int.cast_natCast,Nat.cast_mul] using t
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp g))

#print axioms tally_eq
#print axioms read_inverse
#print axioms read_seen
end
end RectangularH3.Wide29.Forest39.Raster
