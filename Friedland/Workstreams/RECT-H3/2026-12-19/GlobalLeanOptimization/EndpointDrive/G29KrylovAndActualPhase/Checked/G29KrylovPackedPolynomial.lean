import G29PackedDigits
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.Krylov
open Polynomial Finset RectangularH3.Packet.G29Packed
open scoped BigOperators

theorem pack_ofFn_power_sum (B : ℕ) {m : ℕ} (f : Fin m → ℕ) :
    pack B (List.ofFn f) = ∑ i : Fin m, f i * B^i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, pack_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    rw [Finset.mul_sum]
    congr 1
    exact sum_congr rfl (fun i _ => by ac_rfl)

theorem eval_mod_eq_pack {B m : ℕ} (P : ℕ[X])
    (hP : ∀ i<m, P.coeff i<B) :
    P.eval B % B^m = pack B (List.ofFn (fun i : Fin m => P.coeff i)) := by
  let s := max (P.natDegree+1) m
  have hs : P.natDegree<s := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hms : m≤s := le_max_right _ _
  have hcast : ((P.eval B : ℕ) : ZMod (B^m)) =
      (pack B (List.ofFn (fun i : Fin m => P.coeff i)) : ZMod (B^m)) := by
    rw [eval_eq_sum_range' hs, pack_ofFn_power_sum]
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    rw [← Finset.sum_range (fun k => (P.coeff k : ZMod (B^m)) * (B : ZMod (B^m))^k)]
    apply (sum_subset (range_mono hms) _).symm
    intro i _ hi
    have hmi : m ≤ i := le_of_not_gt (fun h => hi (mem_range.mpr h))
    have e : m+(i-m) = i := Nat.add_sub_of_le hmi
    have hzero : (B : ZMod (B^m))^m = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    calc
      (P.coeff i : ZMod (B^m)) * (B : ZMod (B^m)) ^ i =
          (P.coeff i : ZMod (B^m)) * ((B : ZMod (B^m))^m * (B : ZMod (B^m))^(i-m)) := by rw [←pow_add,e]
      _ = 0 := by rw [hzero, zero_mul, mul_zero]
  have hz := congrArg ZMod.val hcast
  simp only [ZMod.val_natCast] at hz
  have hb := pack_lt_pow (B := B) (xs := List.ofFn (fun i : Fin m => P.coeff i))
    (fun d hd => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact hP i.val i.isLt)
  rw [List.length_ofFn] at hb
  rwa [Nat.mod_eq_of_lt hb] at hz

/-- Robust coefficient verification by one packed integer equality. The bound
on each prefix digit, rather than an unproved no-carry assumption, is explicit. -/
theorem prefix_coeff_mod_of_packed_eval {B m p : ℕ} (hB : 0<B)
    (A R U : ℕ[X])
    (hA : ∀ i<m, A.coeff i<B)
    (hR : ∀ i<m, R.coeff i+p*U.coeff i<B)
    (he : A.eval B % B^m = (R.eval B+p*U.eval B) % B^m) :
    ∀ i<m, (A.map (Nat.castRingHom (ZMod p))).coeff i =
      (R.map (Nat.castRingHom (ZMod p))).coeff i := by
  let T := R + C p * U
  have ht : ∀ i<m, T.coeff i<B := by simpa [T, coeff_add, coeff_C_mul] using hR
  have htE : T.eval B=R.eval B+p*U.eval B := by simp [T]
  have hp : pack B (List.ofFn (fun i : Fin m => A.coeff i)) =
      pack B (List.ofFn (fun i : Fin m => T.coeff i)) := by
    rw [← eval_mod_eq_pack A hA, ← eval_mod_eq_pack T ht, htE]
    exact he
  have h : (fun i : Fin m => A.coeff i) = (fun i : Fin m => T.coeff i) :=
    (pack_ofFn_eq_iff hB _ _ (fun i => hA i.val i.isLt) (fun i => ht i.val i.isLt)).mp hp
  intro i hi
  have hc : A.coeff i = T.coeff i := congrFun h ⟨i,hi⟩
  simp only [coeff_map, hc, T, coeff_add, coeff_C_mul, map_add, map_mul]
  change (R.coeff i : ZMod p) + (p : ZMod p) * (U.coeff i : ZMod p) = _
  rw [ZMod.natCast_self, zero_mul, add_zero]
  rfl

#print axioms prefix_coeff_mod_of_packed_eval
end RectangularH3.Krylov
