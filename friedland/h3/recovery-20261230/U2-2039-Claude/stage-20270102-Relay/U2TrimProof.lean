import U2TrimInit
import U2DoubleApply
import U2Paged
namespace RectangularH3.U2Jan.Trim
open Binary
set_option Elab.async false
set_option maxRecDepth 35000
set_option maxHeartbeats 6000000
section
variable {K : Type} [Field K] {w n h seed z : ℕ} (b : Bool → K) (f : Fin w → K)
def ev (z i : ℕ) := ∑ j : Fin w, b (rc w z i j.val) * f j

theorem recover (b0 : b false=0) (b1 : b true=1)
    (move : ∀ x i, i<w → ∀ p, ev b f x 0=0 → ev b f (step w w x p 0) i=ev b f x i)
    (lim : n≤w) (zero : ∀ i, i<n → ev b f z i=0)
    (prev : ∀ i, i<n → ∀ j, j<w-n → rc w z i j=false)
    (ok : Trim.run w n z = true) :
    ∀ j : Fin w, w-n≤j.val → f j=0 := by
  induction n generalizing z with
  | zero =>
    intro j hj
    omega
  | succ n ih =>
    let p := w-(n+1)
    have hs : w-n=p+1 := by unfold p;omega
    rw [Trim.run] at ok
    have bit1 : z.testBit p = true := by
      by_contra hz
      exact Bool.false_ne_true (by simpa only [show w-(n+1)=p from rfl,if_neg hz] using ok)
    have sub : Trim.run w n (drop w z p)=true := by
      simpa only [show w-(n+1)=p from rfl,if_pos bit1] using ok
    have killed : ∀ i, i<n → ev b f (drop w z p) i=0 := by
      intro i hi
      have e := (move z (i+1) (by omega) p (zero 0 (by omega))).trans (zero (i+1) (by omega))
      refine Eq.trans ?_ e
      exact Finset.sum_congr rfl fun j _ => by rw [cut]
    have st := zeroed lim rfl bit1 prev
    have tail := ih (by omega) killed (by rw [hs]; exact st) sub
    intro j hj
    rcases Nat.eq_or_lt_of_le (show p≤j.val from hj) with ej|big
    · have at_j : rc w z 0 j.val=true := by simpa only [rc,Nat.zero_mul,Nat.zero_add,←ej] using bit1
      have term (i : Fin w) : b (rc w z 0 i.val) * f i=if i=j then f j else 0 := by
        by_cases he : i=j
        · subst i;rw [at_j,b1,one_mul,if_pos rfl]
        rw [if_neg he]
        by_cases hi : i.val<p
        · rw [prev 0 (by omega) _ hi,b0,zero_mul]
        have hn : i.val≠j.val := fun eq => he (Fin.ext eq)
        rw [tail i (by omega),mul_zero]
      have start := zero 0 (by omega)
      unfold ev at start
      rw [Finset.sum_congr rfl (fun i _ => term i),Finset.sum_ite_eq' _ j,if_pos (Finset.mem_univ j)] at start
      exact start
    exact tail j (by omega)

theorem sound (b0 : b false=0) (b1 : b true=1)
    (move : ∀ x i, i<w → ∀ p, ev b f x 0=0 → ev b f (step w w x p 0) i=ev b f x i)
    (v : ℕ → ℕ) (hp : 0<h) (zero : ∀ i, i<h → ev b f (pack w v h) i=0)
    (ok : test h w seed v = true) (j : Fin w) : f j=0 := by
  have init (i : ℕ) (hi : i<w) : ev b f (ordered h w seed v) i=0 := by
    have he := Nat.mod_lt (row 32 i seed) hp
    refine Eq.trans ?_ (zero _ he)
    unfold ev ordered
    exact Finset.sum_congr rfl fun k _ => by rw [pack_in _ hi k.isLt,pack_in _ he k.isLt]
  exact recover b f b0 b1 move le_rfl init (fun _ _ _ bad => by omega) ok j (by omega)
end
#print axioms sound
end RectangularH3.U2Jan.Trim
