import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Sqrt

namespace RectangularH3.LowDeficit

/-- HIGHER §4 wide square-root branch. The three-owner core and all spare
rows use the original (k=\lceil 2\sqrt b\rceil), not a new witness. -/
theorem higher_sqrt_core_budget1759 (a b E : ℕ)
    (hb : 350 ≤ b) (hab : a ≤ b) (hE : 2*b < E)
    (hQ : 4*E < 5*(a+b-2)) :
    let k := (4*b-1).sqrt + 1
    let n := k-3
    let B := b-k
    4*b ≤ k^2 ∧ k = 3+n ∧ k+B=b ∧
      3+2*n < a ∧ k ≤ B/3 ∧
      (a-1)*k ≤ (a-(3+2*n))*(B/3) ∧
      2*B ≤ E ∧ E ≤ 3*B ∧ 2*k + E < 2*((a-1)+(b-1)) := by
  dsimp only
  let q := (4*b-1).sqrt
  let k := q+1
  let n := k-3
  let B := b-k
  change 4*b ≤ k^2 ∧ k=3+n ∧ k+B=b ∧ 3+2*n<a ∧ k≤B/3 ∧
    (a-1)*k≤(a-(3+2*n))*(B/3) ∧ 2*B≤E ∧ E≤3*B ∧
    2*k+E < 2*((a-1)+(b-1))
  have hq2 : q^2 ≤ 4*b-1 := Nat.sqrt_le' _
  have hklo : 4*b ≤ k^2 := by
    have hh := Nat.sqrt_lt'.mp (Nat.lt_succ_self q)
    change 4*b-1 < k^2 at hh
    omega
  have h3k : 3 ≤ k := by
    by_contra! h
    have hh : k^2 ≤ 2^2 := Nat.pow_le_pow_left (by omega) _
    omega
  have hb' : (350:ℚ) ≤ b := by exact_mod_cast hb
  have hq' : (q:ℚ)^2 ≤ 4*(b:ℚ) := by
    exact_mod_cast (hq2.trans (Nat.sub_le _ _))
  have hqpos : (0:ℚ) ≤ q := by positivity
  have hku : (100:ℚ)*(k:ℚ) < 11*b := by
    by_contra! hh
    have hqlo : 11*(b:ℚ)-100 ≤ 100*(q:ℚ) := by
      have hkq : (k:ℚ) = q+1 := by simp [k]
      linarith
    have hqlo0 : 0 ≤ 11*(b:ℚ)-100 := by linarith
    have hsquare := (sq_le_sq₀ hqlo0 (by positivity : 0 ≤ 100*(q:ℚ))).2 hqlo
    have hprod : 0 ≤ ((b:ℚ)-350)*(121*b+150) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith only [hsquare,hq',hprod]
  have hka : k=3+n := by dsimp only [n]; omega
  have hklt : k < b := by
    by_contra! hh
    have hn : (b:ℚ) ≤ k := by exact_mod_cast hh
    linarith
  have hkB : k+B=b := by dsimp only [B]; omega
  have hB' : (B:ℚ) = b-k := by
    exact Nat.cast_sub hklt.le
  have hAl : 3*b < 5*a := by omega
  have hAl' : 3*(b:ℚ) < 5*a := by exact_mod_cast hAl
  have hp0 : (3+2*n:ℚ) < (11/30)*(a:ℚ) := by
    have hk' : (k:ℚ) = 3+n := by exact_mod_cast hka
    linarith
  have hp : 3+2*n < a := by
    have hh : (3+2*(n:ℚ)) < (a:ℚ) := by linarith
    exact_mod_cast hh
  have hTp : 29*(b:ℚ)/100 < (B/3:ℕ) := by
    have ht : B ≤ 3*(B/3)+2 := by omega
    have ht' : (B:ℚ) ≤ 3*((B/3:ℕ):ℚ)+2 := by exact_mod_cast ht
    linarith
  have hkt : k≤B/3 := by
    have hh : (k:ℚ) ≤ (B/3:ℕ) := by linarith
    exact_mod_cast hh
  have htcap : (a-1)*k≤(a-(3+2*n))*(B/3) := by
    have hcast : ((a-(3+2*n):ℕ):ℚ) = (a:ℚ)-(3+2*(n:ℚ)) := by
      push_cast [Nat.cast_sub hp.le]

    have hA0 : 0 ≤ (a:ℚ) := by positivity
    have hA1 : (19/30)*(a:ℚ) ≤ ((a-(3+2*n):ℕ):ℚ) := by linarith
    have h1 := mul_le_mul hA1 hTp.le (by positivity : 0 ≤ 29*(b:ℚ)/100)
      (Nat.cast_nonneg (a-(3+2*n)))
    have h2 := mul_le_mul_of_nonneg_left hku.le hA0
    have h3 := mul_le_mul_of_nonneg_right
      (show ((a-1:ℕ):ℚ) ≤ a by exact_mod_cast Nat.sub_le a 1)
      (Nat.cast_nonneg k : (0:ℚ) ≤ k)
    have hc : ((a-1:ℕ):ℚ)*(k:ℚ) ≤ ((a-(3+2*n):ℕ):ℚ)*((B/3:ℕ):ℚ) := by
      have hh : (0:ℚ) ≤ a*b := by positivity
      nlinarith only [h1,h2,h3,hh]
    exact_mod_cast hc
  have hEu : E ≤ 3*B := by
    have hEu' : 2*E < 5*b := by omega
    have ht : 2*(E:ℚ) < 5*b := by exact_mod_cast hEu'
    have hh : (E:ℚ) ≤ 3*B := by linarith
    exact_mod_cast hh
  refine ⟨hklo,hka,hkB,hp,hkt,htcap,by omega,hEu,?_⟩
  have hku' : 100*k < 11*b := by exact_mod_cast hku
  omega

#print axioms higher_sqrt_core_budget1759
end RectangularH3.LowDeficit
