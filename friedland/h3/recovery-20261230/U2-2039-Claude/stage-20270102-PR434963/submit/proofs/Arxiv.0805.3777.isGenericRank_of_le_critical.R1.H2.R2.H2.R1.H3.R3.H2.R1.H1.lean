import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Order.Floor.Div

/- Uniform two-group interpolation for the strict rectangular case of
   S. Friedland, Generic and maximal ranks of 3-tensors, Conjecture 5.1.
   Based on the contributors' V24 manuscript and the DuetU2, U2Jan and
   RectangularH3 formalizations. The finite-grid specialization is the
   upstream CriticalReduction.bounded_of_witness.
-/
namespace RectangularH3
def expected (a b c : ℕ) := a*b*c ⌈/⌉ (a+b+c-2)
def GridSpan (a b c r : ℕ) : Prop :=
  let D := 2*(a*b*c)+1
  ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))
end RectangularH3

/- U2CentralBalance -/
section
/- A common integral translation replaces rounding in the small-ratio case.
   No non-linear arithmetic tactic or external decision procedure. -/
namespace RectangularH3.U2Jan.CentralBalance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Good (m P : Nat) : Prop := 47*m ≤ 100*P ∧ 100*P ≤ 53*m

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sides {m D d M C : Nat}
    (hm : 1000 ≤ m) (hD : 260 ≤ D) (lo : D ≤ d) (hi : d ≤ D+2)
    (ms : m ≤ M) (mt : M ≤ m+1) (hc : C ≤ 5*m) :
    let y := C + D*(m/2)
    let q := y/d
    let e := if y%d = 0 then 0 else 1
    Good m q ∧ Good m (M-q-e) ∧ q+e ≤ M ∧ y ≤ M*d := by
  let y := C+D*(m/2)
  let q := y/d
  have upper : 52*q ≤ m+52*(m/2) := by
    have h1 := Nat.mul_le_mul_right q lo
    have h2 : d*q ≤ y := Nat.mul_div_le y d
    have h3 := Nat.mul_le_mul_right m hD
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < D)
    rw [Nat.mul_add,Nat.mul_left_comm D 52 q,Nat.mul_left_comm D 52 (m/2)]
    unfold y at h2
    omega
  have lower : 130*(m/2) < 131*(q+1) := by
    have h1 : y < d*(q+1) := by
      rw [Nat.mul_comm]
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp
      exact Nat.lt_succ_self q
    have h2 := Nat.mul_le_mul_right (q+1) (show 130*d ≤ 131*D by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc] at h2
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    rw [Nat.mul_left_comm D 130,Nat.mul_left_comm D 131]
    unfold y at h1
    omega
  have cc : q+1 ≤ M := by omega
  have fit : y ≤ M*d := by
    apply Nat.le_of_lt
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (show q < M by omega)
  change Good m q ∧ Good m (M-q-(if y%d = 0 then 0 else 1)) ∧
    q+(if y%d = 0 then 0 else 1) ≤ M ∧ y ≤ M*d
  unfold Good
  split <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fill {m P K d dm l : Nat} (hm : 1000 ≤ m) (hs : Good m P)
    (hd : d ≤ dm) (hdm : 1000*dm ≤ 304*m) (hl : 7 ≤ l)
    (hll : 100*l ≤ 45*m) (hk : 69*m ≤ 100*K) :
    l ≤ P ∧ P ≤ K ∧ P+2*(dm+1) ≤ (P-d)*l := by
  unfold Good at hs
  have w := Nat.mul_le_mul_left (P-d) hl
  rw [Nat.mul_comm (P-d) 7] at w
  omega

end RectangularH3.U2Jan.CentralBalance
end

/- U2CentralShift -/
section
/- The offset in (68) can be chosen among nine explicit values.
   C is translated by subtracting the minimum of the cumulative sums.
   D denotes 2m-b, not floor(2r/a)-b. -/
namespace RectangularH3.U2Jan.CentralShift

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Bad (c d j : Nat) : Prop :=
  1 ≤ (c + 15*j) % d ∧ (c + 15*j) % d ≤ 15

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem unique {c d j k : Nat} (hd : 135 ≤ d) (hj : j < 9) (hk : k < 9)
    (u : Bad c d j) (v : Bad c d k) : j = k := by
  unfold Bad at u v
  have f := Nat.mod_add_div (c+15*j) d
  have g := Nat.mod_add_div (c+15*k) d
  have eq : (c+15*j)/d = (c+15*k)/d := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro e
      have h := Nat.mul_le_mul_left d (show (c+15*k)/d+1 ≤ (c+15*j)/d from e)
      rw [Nat.mul_succ] at h
      omega
    · apply Nat.le_of_not_gt
      intro e
      have h := Nat.mul_le_mul_left d (show (c+15*j)/d+1 ≤ (c+15*k)/d from e)
      rw [Nat.mul_succ] at h
      omega
  rw [eq] at f
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nine {a : Nat} (ha : a ≤ 8) (C d : Nat → Nat) (hd : ∀ i, i < a → 135 ≤ d i) :
    ∃ j, j < 9 ∧ ∀ i, i < a → ¬ Bad (C i) (d i) j := by
  classical
  let f : Nat → Nat := fun i =>
    if h : ∃ j, j < 9 ∧ Bad (C i) (d i) j then Classical.choose h else 9
  have hit (i j : Nat) (hi : i < a) (hj : j < 9) (b : Bad (C i) (d i) j) : f i = j := by
    have h : ∃ j, j < 9 ∧ Bad (C i) (d i) j := ⟨j,hj,b⟩
    dsimp only [f]
    rw [dif_pos h]
    exact unique (hd i hi) (Classical.choose_spec h).1 hj (Classical.choose_spec h).2 b
  have missing : ∃ j, j ∈ List.range 9 ∧ j ∉ (List.range a).map f := by
    apply Classical.byContradiction
    intro no
    have sub : List.range 9 ⊆ (List.range a).map f := by
      intro j hj
      exact Classical.byContradiction (fun hn => no ⟨j,hj,hn⟩)
    have e := List.nodup_range.length_le_of_subset sub
    rw [List.length_range,List.length_map,List.length_range] at e
    omega
  obtain ⟨j,hj,out⟩ := missing
  have sj := List.mem_range.mp hj
  refine ⟨j,sj,?_⟩
  intro i hi bad
  exact out (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,hit i j hi sj bad⟩)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem offset {a D m : Nat} (ha : a ≤ 8) (large : 135 ≤ D)
    (C d M : Nat → Nat) (hc : ∀ i, i < a → C i ≤ 13*D)
    (hd : ∀ i, i < a → D ≤ d i) (hm : ∀ i, i < a → m ≤ M i) :
    ∃ z, z ≤ 120 ∧ z % 15 = 0 ∧ ∀ i, i < a →
      let q := (C i + z) / d i
      let r := (C i + z) % d i
      let e := if r = 0 then 0 else 1
      q ≤ 13 ∧ (r = 0 ∨ 16 ≤ r) ∧ m ≤ M i - q - e + 14 := by
  obtain ⟨j,hj,safe⟩ := nine ha C d (fun i hi => Nat.le_trans large (hd i hi))
  refine ⟨15*j,by omega,by omega,?_⟩
  intro i hi
  have md := hd i hi
  have mc := hc i hi
  have mm := hm i hi
  have sh := safe i hi
  unfold Bad at sh
  have h : (C i+15*j)/d i < 14 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < d i)).mpr (by omega)
  dsimp only
  split <;> omega

end RectangularH3.U2Jan.CentralShift
end

/- U2CentralRep -/
section
/- V24 (85) and (86): arithmetic implications only.
   D = 2m-b.  The variables p,l,n are p_i, ell_g, n_i. -/
namespace RectangularH3.U2Jan.CentralRep
variable {m D K l p n d e f q r s δ a : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Gate85 (K l p n d e f q r δ : Nat) : Prop :=
  let u := l-q-f
  let P := p+e
  0 < u ∧
  (P*n ≤ K*u ∨
    (n < K ∧ 3*q+1+l ≤ p ∧ r+q*(n-d) ≤ δ ∧
     2*P ≤ 5*u ∧ (2*u < P → K+5 ≤ p)))
-- The B condition on the preceding extra point is handled by room74.
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem room74 (q0 : q ≤ 13) (rr : 16 ≤ r)
    (M : Nat) (hp : p+q+1 = M) (sum : M+1 ≥ K+d)
    (dk : d < K) : 2*d ≤ p+r ∧ K+d ≤ p+r := by
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gateII (hm : 1175 ≤ m) (pe : p+e ≤ m+1)
    (ef : f ≤ 1) (hq : q ≤ 13) (ln : 43*m ≤ 100*l+100)
    (low : 95*m ≤ 100*δ) (rn : 1000*r ≤ 504*m)
    (dn : n ≤ d+2) (nk : n < K) (pk : K+5 ≤ p)
    (gap : l+40 ≤ p) : Gate85 K l p n d e f q r δ := by
  have u := Nat.mul_le_mul_right (n-d) hq
  unfold Gate85
  dsimp only
  exact ⟨by omega, .inr ⟨nk,by omega,by omega,by omega,fun _ => pk⟩⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gateI (hm : 1175 ≤ m) (ef : f ≤ 1) (hq : q ≤ 13)
    (ln : 43*m ≤ 100*l+100) (low : 195*m ≤ 100*δ)
    (rn : 1000*r ≤ 504*m) (kk : 100*K ≤ 53*m) (dd : 47*m ≤ 100*d)
    (idn : K*l+r = (p+e)*n + δ + q*(d+1) + f*(s+1)) :
    Gate85 K l p n d e f q r δ := by
  have fq := Nat.mul_le_mul_left K ef
  rw [Nat.mul_one] at fq
  have bound : 100*(K*q) ≤ 100*(q*(d+1)) + 78*m := by
    have u : 100*K ≤ 100*(d+1)+6*m := by omega
    have v := Nat.mul_le_mul_left q u
    rw [Nat.mul_add, Nat.mul_left_comm q 100, Nat.mul_left_comm q 100 (d+1),
        Nat.mul_comm q K, Nat.mul_comm q (6*m)] at v
    have z := Nat.mul_le_mul_left (6*m) hq
    rw [Nat.mul_comm _ 13] at z
    omega
  have ge : l-q-f+f+q=l := by omega
  have t := congrArg (fun x => K*x) ge
  change K*(l-q-f+f+q)=K*l at t
  rw [Nat.mul_add,Nat.mul_add] at t
  unfold Gate85
  dsimp only
  exact ⟨by omega,.inl (by omega)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gate86big (a7 : 7 ≤ a) (a8 : a ≤ 8) (hd : 297*m ≤ 1000*D)
    (hk : K+D ≤ m) (ld : (a-3)*(100*m) ≤ 100*δ+105*m) :
    (a-3)*K ≤ δ := by
  have alt : a=7 ∨ a=8 := by omega
  rcases alt with h|h
  · subst a
    rw [show 7-3=4 by decide] at ld ⊢
    omega
  · subst a
    rw [show 8-3=5 by decide] at ld ⊢
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def extra (K l p n : Nat) : Nat := (K*l-p*n+(l-1))/l

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gate86small (hm : 1175 ≤ m) (a6 : a ≤ 6)
    (ef : f ≤ 1) (ee : e ≤ 1) (hq : q ≤ 13)
    (ln : 43*m ≤ 100*l+100) (low : 95*m ≤ 100*δ) (hi : δ ≤ 4*(m+1))
    (hn : 1000*n ≤ 504*m) (hd : 1000*(d+1) ≤ 504*m) (rs : s ≤ d)
    (idn : K*l+r = (p+e)*n + δ + q*(d+1) + f*(s+1)) :
    extra K l p n ≤ 27 ∧ (a-3)*extra K l p n ≤ δ ∧
    ∀ P du, m ≤ P+14 → du ≤ D+2 → 2*D+47 < m → 2*du+extra K l p n ≤ P := by
  have us := Nat.mul_le_mul_right (s+1) ef
  have un := Nat.mul_le_mul_right n ee
  have ud := Nat.mul_le_mul_right (d+1) hq
  rw [Nat.one_mul] at us un
  rw [Nat.add_mul] at idn
  have mx : extra K l p n < 28 := by
    unfold extra
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < l)).mpr
    omega
  have b := Nat.mul_le_mul_right (extra K l p n) (show a-3 ≤ 3 by omega)
  exact ⟨by omega,by omega,by intros <;> omega⟩
end RectangularH3.U2Jan.CentralRep
end

/- U2CentralPlan -/
section
namespace RectangularH3.U2Jan.CentralPlan
open CentralBalance CentralShift CentralRep
variable {a m D : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Table where
  C : Nat → Nat
  d : Nat → Nat
  M : Nat → Nat
  K : Nat → Nat
  l : Nat → Nat
  N : Nat → Nat
  sigma : Nat → Nat
  prev : Nat → Nat

/- K,l,N,sigma are indexed by the incoming first source i, hence at receiver i+2. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Shape (T : Table) (a m D : Nat) : Prop where
  order : 5 ≤ a ∧ a ≤ 8
  source : ∀ i, i < a → m ≤ T.M i ∧ T.M i ≤ m+1 ∧ D ≤ T.d i ∧ T.d i ≤ D+2
  prev : ∀ i, i < a → T.prev i < a
  balance : ∀ i, i < a →
    T.N i + T.M i * T.d i + T.C (T.prev i) = T.K i*T.l i + T.sigma i + T.C i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def q (T : Table) (z i : Nat) := (T.C i + z)/T.d i
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def r (T : Table) (z i : Nat) := (T.C i + z)%T.d i
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def e (T : Table) (z i : Nat) := if r T z i = 0 then 0 else 1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def p (T : Table) (z i : Nat) := T.M i - q T z i - e T z i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Low (T : Table) (a m D : Nat) : Prop extends Shape T a m D where
  width : 1000 ≤ m ∧ 260 ≤ D ∧ 1000*(D+2) ≤ 304*m
  shifts : ∀ i, i < a → T.C i ≤ 5*m
  size : ∀ i, i < a → 69*m ≤ 100*T.K i ∧ 100*T.l i ≤ 45*m ∧
    D+2+6 ≤ T.l i ∧ 2*(m+1)+T.sigma i ≤ T.N i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Checks73 (T : Table) (a m D z : Nat) : Prop :=
  1 ≤ D ∧ 3*(D+2) ≤ m ∧ ∀ i, i < a →
    2 ≤ T.d i ∧ T.C i+z ≤ T.M i*T.d i ∧ ∀ g, g < a →
    T.d i+6 ≤ T.l g ∧ 2*(m+1)+T.sigma g ≤ T.N g ∧
    ∀ u, u=p T z i ∨ u=q T z i → T.l g ≤ u ∧ u ≤ T.K g ∧
      u+2*(D+2+1) ≤ (u-T.d i)*T.l g

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lowPlan {T : Table} (h : Low T a m D) : Checks73 T a m D (D*(m/2)) := by
  obtain ⟨hm,hd,dm⟩ := h.width
  refine ⟨by omega,by omega,?_⟩
  intro i hi
  obtain ⟨ms,mt,ds,dt⟩ := h.source i hi
  obtain ⟨b,c,_,f⟩ := sides hm hd ds dt ms mt (h.shifts i hi)
  refine ⟨by omega,f,?_⟩
  intro g hg
  obtain ⟨hk,hll,hl,hN⟩ := h.size g hg
  refine ⟨by omega,hN,?_⟩
  intro u hu
  apply fill hm _ dt dm (by omega) hll hk
  rcases hu with h1|h1
  · subst u
    exact c
  · subst u
    exact b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure High (T : Table) (a m D : Nat) : Prop extends Shape T a m D where
  width : 1175 ≤ m ∧ 135 ≤ D ∧ 297*m ≤ 1000*D ∧ 1000*(D+3) ≤ 504*m
  shifts : ∀ i, i < a → T.C i ≤ 13*D
  size : ∀ i, i < a → T.K i+D ≤ m ∧ 43*m ≤ 100*T.l i+100 ∧
    (a-2)*m ≤ T.N i ∧ T.N i ≤ (a-2)*(m+1) ∧ 100*(T.sigma i+16) ≤ 105*m
  gap : ∀ i, i < a → let j := T.prev i
    T.d i < T.K i ∧ T.d j < T.K i ∧ T.d i ≤ T.d j+1 ∧
    T.K i+T.d j ≤ T.M j+1
  mode : ∀ i, i < a →
    (T.d i+1 < T.K i ∧ T.l i + 54 ≤ m) ∨
    (6 ≤ a ∧ 100*T.K i ≤ 53*m ∧ 47*m ≤ 100*T.d (T.prev i))
  small : ∀ i, i < a → a ≤ 6 → 2*D+47 < m ∧ T.l i+14 ≤ m

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def delta (T : Table) (z i : Nat) :=
  T.N i-(p T z i + e T z i + q T z (T.prev i) + e T z (T.prev i) + T.sigma i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ChecksRep (T : Table) (a z : Nat) : Prop :=
  ∀ i, i < a →
   let j := T.prev i
   let K := T.K i
   let l := T.l i
   let n := T.d i+1
   let v := extra K l (p T z i) n
   2 ≤ T.d i ∧ T.d i < K ∧ T.d j < K ∧ T.C i+z ≤ T.M i*T.d i ∧
   (∀ g, g < a → T.K g+5 ≤ p T z i) ∧
   (e T z j = 1 → 2*T.d j ≤ p T z j+r T z j ∧ K+T.d j ≤ p T z j+r T z j) ∧
   p T z i + e T z i + q T z j + e T z j + T.sigma i ≤ T.N i ∧
   Gate85 K l (p T z i) n (T.d j) (e T z i) (e T z j) (q T z j) (r T z i) (delta T z i) ∧
   ((a-3)*K ≤ delta T z i ∨
     (l ≤ p T z i ∧ (a-3)*v ≤ delta T z i ∧ ∀ u, u < a → 2*T.d u+v ≤ p T z u))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem count {N b M d C c K l S x y P q f t s w : Nat}
    (h : N+M*d+c=K*l+S+C)
    (u : M = P+x) (vx : t+d*x=C+b) (vy : s+w*q=c+b)
    (hw : N=y+(P+q+f+S)) (hf : f=0 ∧ s=0 ∨ f=1) :
    K*l+t=P*(d+1)+y+q*(w+1)+f*(s+1) := by
  rw [u,Nat.add_mul,Nat.mul_comm x d] at h
  rw [Nat.mul_comm w q] at vy
  rw [Nat.mul_succ,Nat.mul_succ]
  rcases hf with ⟨e1,e2⟩|e1
  · rw [e1,Nat.zero_mul]
    omega
  · rw [e1,Nat.one_mul]
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem slack {N P q f S : Nat} (a5 : 5 ≤ a) (a8 : a ≤ 8)
    (hn : (a-2)*m ≤ N) (hs : 100*(S+16) ≤ 105*m)
    (hp : P ≤ m+1) (hq : q ≤ 13) (hf : f ≤ 1) :
    let w := P+q+f+S
    w ≤ N ∧ (a-3)*(100*m) ≤ 100*(N-w)+105*m ∧ 95*m ≤ 100*(N-w) ∧
    (6 ≤ a → 195*m ≤ 100*(N-w)) := by
  dsimp only
  have h : a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem highPlan {T : Table} (h : High T a m D) :
    ∃ z, z ≤ 120 ∧ z%15=0 ∧ ChecksRep T a z := by
  obtain ⟨hm,hd,hb,ht⟩ := h.width
  obtain ⟨ha,h8⟩ := h.order
  obtain ⟨z,hz,hz',ok⟩ := offset (m:=m) h8 hd T.C T.d T.M h.shifts
    (fun i hi => (h.source i hi).2.2.1) (fun i hi => (h.source i hi).1)
  have bounds (i : Nat) (hi : i<a) :
      q T z i ≤ 13 ∧ (r T z i = 0 ∨ 16 ≤ r T z i) ∧ m ≤ p T z i + 14 :=
    ok i hi
  have ee (i : Nat) : e T z i ≤ 1 := by unfold e; split <;> omega
  have splitM (i : Nat) (hi : i<a) : T.M i = p T z i+e T z i+q T z i := by
    have oq := (bounds i hi).1
    have oe := ee i
    have om := (h.source i hi).1
    unfold p
    omega
  have allK (i : Nat) (hi : i<a) (g : Nat) (hg : g<a) : T.K g+5 ≤ p T z i := by
    have op := (bounds i hi).2.2
    have os := (h.size g hg).1
    omega
  have rr (i : Nat) (hi : i<a) : r T z i < T.d i := by
    have od := (h.source i hi).2.2.1
    exact Nat.mod_lt _ (by omega)
  refine ⟨z,hz,hz',?_⟩
  intro i hi
  dsimp only
  let j := T.prev i
  have hj : j < a := h.prev i hi
  obtain ⟨_,mi,di,di'⟩ := h.source i hi
  obtain ⟨_,_,_,dj'⟩ := h.source j hj
  obtain ⟨kD,ln,hn,hu,hs⟩ := h.size i hi
  have gap : T.d i < T.K i ∧ T.d j < T.K i ∧ T.d i ≤ T.d j+1 ∧
      T.K i+T.d j ≤ T.M j+1 := h.gap i hi
  obtain ⟨ki,kj,dd,add⟩ := gap
  obtain ⟨qj,sj,_⟩ := bounds j hj
  have pm := (bounds i hi).2.2
  have sm := splitM i hi
  have sp : p T z i+e T z i ≤ m+1 := by omega
  have fj := ee j
  have sl := slack ha h8 hn hs sp qj fj
  change _ ≤ _ ∧ (a-3)*(100*m) ≤ 100*delta T z i+105*m ∧
    95*m ≤ 100*delta T z i ∧ (6≤a → 195*m ≤ 100*delta T z i) at sl
  obtain ⟨cover,big,low,six⟩ := sl
  have dEq : T.N i = delta T z i +
      (p T z i + e T z i + q T z j + e T z j + T.sigma i) :=
    (Nat.sub_add_cancel cover).symm
  have smj := splitM j hj
  have ident := count (h.balance i hi) sm
    (Nat.mod_add_div (T.C i + z) (T.d i)) (Nat.mod_add_div (T.C j + z) (T.d j))
    dEq (show e T z j = 0 ∧ r T z j = 0 ∨ e T z j = 1 by
      unfold e
      split
      · exact .inl ⟨rfl,by assumption⟩
      · exact .inr rfl)
  change T.K i*T.l i+r T z i=(p T z i+e T z i)*(T.d i+1)+delta T z i+
     q T z j*(T.d j+1)+e T z j*(r T z j+1) at ident
  have ri := rr i hi
  have rj := rr j hj
  have nr : 1000*r T z i ≤ 504*m := by omega
  refine ⟨by omega,ki,kj,?_,allK i hi,?_,cover,?_,?_⟩
  · apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < T.d i)).mp
    change q T z i < T.M i
    have hQi := (bounds i hi).1
    have hMi := (h.source i hi).1
    omega
  · intro nonzero
    have risk : 16 ≤ r T z j := by
      rcases sj with h0|h0
      · change e T z j = 1 at nonzero
        simp [e,h0] at nonzero
      exact h0
    exact room74 (p:=p T z j) (d:=T.d j) qj risk (T.M j) (by change e T z j = 1 at nonzero; omega) add kj
  · rcases h.mode i hi with h1|h2
    · exact gateII hm sp fj qj ln low nr (Nat.succ_le_succ dd) h1.1 (allK i hi i hi) (by omega)
    exact gateI hm fj qj ln (six h2.1) nr h2.2.1 h2.2.2 ident
  · by_cases h7 : 7 ≤ a
    · exact .inl (gate86big h7 h8 hb kD big)
    have h6 : a ≤ 6 := by omega
    have hx := Nat.mul_le_mul_right (m+1) (show a-2 ≤ 4 by omega)
    have htop : delta T z i ≤ 4*(m+1) := by omega
    obtain ⟨sep,ll⟩ := h.small i hi h6
    obtain ⟨_,okv,okp⟩ := gate86small (D:=D) hm h6 fj (ee i) qj ln low htop
      (by omega) (by omega) (Nat.le_of_lt rj) ident
    exact .inr ⟨by omega,okv,fun u hu => okp (p T z u) (T.d u)
      (bounds u hu).2.2 (h.source u hu).2.2.2 sep⟩

end RectangularH3.U2Jan.CentralPlan
end

/- U2CentralGap -/
section
namespace RectangularH3.U2Jan.CentralGap
variable {a b c E L : Nat}

/- 3 E / a - b > 3/2 from the central upper edge and the exact deficit. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem margin (ord : a = 7 ∨ a = 8) (hb : 2001 ≤ b)
    (hl : L+2=a+b) (short : c+6 ≤ 2*L) (floor : E = a*b*L/(L+c)) :
    2*(a*b)+3*a < 6*E := by
  have pos : 0 < L+c := by omega
  have t : a*b*L < (E+1)*(L+c) :=
    (Nat.div_lt_iff_lt_mul pos).mp (by rw [←floor]; omega)
  apply Nat.lt_of_not_ge
  intro bad
  have h1 := Nat.mul_le_mul_left (2*(a*b)+(3*a+6)) (show L+c+6 ≤ 3*L by omega)
  have h2 := Nat.mul_le_mul_right (L+c) (show 6*(E+1) ≤ 2*(a*b)+(3*a+6) by omega)
  rw [Nat.mul_add _ (L+c) 6, Nat.mul_comm _ 6, Nat.add_mul _ _ (3*L),
      Nat.mul_assoc 2, Nat.mul_left_comm (a*b) 3, Nat.mul_left_comm (3*a+6) 3] at h1
  rw [Nat.mul_assoc 6] at h2
  rcases ord with rfl|rfl
  · rw [show 3*7+6=27 by decide] at h1 h2
    omega
  · rw [show 3*8+6=30 by decide] at h1 h2
    omega

/- The deficit has increments of a rounded arithmetic progression. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def K (a E i : Nat) : Nat := ((i+1)*E+(a-1))/a - (i*E+(a-1))/a

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem three (ord : a=7 ∨ a=8) (large : 2*(a*b)+3*a < 6*E) (i : Nat) :
    b < K a E i + K a E (i+1) + K a E (i+2) ∧
    b < K a E i + K a E (i+1) + K a E (i+3) := by
  by_cases low : b < 3*(E/a)
  · have each (x : Nat) : E/a ≤ K a E x := by
      unfold K
      rw [Nat.succ_mul]
      rcases ord with rfl|rfl <;> omega
    have h0 := each i
    have h1 := each (i+1)
    have h2 := each (i+2)
    have h3 := each (i+3)
    omega
  unfold K
  simp only [Nat.add_mul,Nat.one_mul]
  by_cases hit : b = 3*(E/a)
  · rcases ord with rfl|rfl <;> omega
  rcases ord with rfl|rfl <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem both (ord : a=7 ∨ a=8) (hb : 2001 ≤ b)
    (hl : L+2=a+b) (short : c+6 ≤ 2*L) (floor : E = a*b*L/(L+c))
    (i d : Nat) (eq : d + K a E i + K a E (i+1) = b) :
    d < K a E (i+2) ∧ d < K a E (i+3) := by
  obtain ⟨u,v⟩ := three ord (margin ord hb hl short floor) i
  omega
end RectangularH3.U2Jan.CentralGap
end

/- U2CentralWidth -/
section
/- V24 (81) in scaled nonnegative arithmetic. The common additive constant
   is eliminated by comparing the entry with a zero of the translated table. -/
namespace RectangularH3.U2Jan.CentralWidth
variable {a b m t D : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def weight (a x y z i j k e : Nat) := x*i+y*j+z*k+a*e

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem width {x y z i j k e i' j' k' e' C s s' : Nat}
    (ha : 5 ≤ a) (hu : a ≤ 8)
    (total : x+y+z = 2*b+t+a-4)
    (hi : i' < a) (hj : j' < a) (hk : k' < a) (he : e' ≤ 3) (hs : s < a)
    (eq : a*C+weight a x y z i j k e+s' = weight a x y z i' j' k' e'+s) :
    8*C ≤ 7*(2*b+t+4)+32 := by
  have aux (r h : Nat) (lt : h < a) : 8*(r*h) ≤ a*(7*r) := by
    have w := Nat.mul_le_mul_left r (show 8*h ≤ a*7 by omega)
    rw [Nat.mul_left_comm r 8,←Nat.mul_assoc r a, Nat.mul_comm r a,Nat.mul_assoc a r, Nat.mul_comm r 7] at w
    exact w
  have xx := aux x i' hi
  have yy := aux y j' hj
  have zz := aux z k' hk
  have ee := Nat.mul_le_mul_left a he
  rw [Nat.mul_comm a 3] at ee
  have add := Nat.mul_le_mul_left a (show 7*x+7*y+7*z ≤ 7*(2*b+t+4) by omega)
  rw [Nat.mul_add, Nat.mul_add a (7*x)] at add
  unfold weight at eq
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < a)
  rw [Nat.mul_left_comm a 8,Nat.mul_add a _ 32,Nat.mul_comm a 32]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem low {C : Nat} (hm : 1000 ≤ m) (hb : b ≤ 2*m) (ht : 100*t ≤ 43*b)
    (w : 8*C ≤ 7*(2*b+t+4)+32) : C ≤ 5*m := by omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem high {C : Nat} (hd : 350 ≤ D) (hb : 175*b ≤ 1000*D)
    (ht : 100*t ≤ 303*D) (w : 8*C ≤ 7*(2*b+t+4)+32) : C ≤ 13*D := by omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem highRate (hb : 2001 ≤ b)
    (ht : t ≤ b) (hr : 43*b < 100*t) (hL : 2*(a+b-2) ≤ 2*b+12)
    (lower : b*t < (D+2)*(2*(a+b-2)+t)) :
    350 ≤ D ∧ 175*b ≤ 1000*D ∧ 100*t ≤ 303*D := by
  have up := Nat.mul_le_mul_left (D+2) (show 2*(a+b-2)+t ≤ 3*b+12 by omega)
  have mid : b*(t*100) < b*((D+2)*301) := by
    have w := Nat.mul_le_mul_left (D+2) (show (3*b+12)*100 ≤ b*301 by omega)
    rw [Nat.mul_left_comm b (D+2) 301]
    have step : b*t*100 < (D+2)*(3*b+12)*100 := Nat.mul_lt_mul_of_pos_right
        (Nat.lt_of_lt_of_le lower up) (by decide)
    rw [Nat.mul_assoc, Nat.mul_assoc (D+2)] at step
    exact Nat.lt_of_lt_of_le step w
  have v := Nat.lt_of_mul_lt_mul_left mid
  rw [Nat.mul_comm t 100, Nat.mul_comm (D+2) 301] at v
  have lift : 175*b ≤ 1000*D := by
    have u := Nat.mul_le_mul_left b (Nat.le_of_lt hr)
    rw [Nat.mul_left_comm b 100, Nat.mul_left_comm b 43] at u
    have H := Nat.mul_le_mul_left (D+2) (show 1000*(2*(a+b-2)+t) ≤ 2009*b+1000*t by omega)
    rw [Nat.mul_left_comm (D+2) 1000, Nat.mul_add (D+2) (2009*b) (1000*t),
      Nat.mul_left_comm (D+2) 2009,Nat.mul_left_comm (D+2) 1000 t,
      Nat.add_mul D 2 b,Nat.add_mul D 2 t] at H
    by_cases bad : 1000*D < 175*b
    · have m1 := Nat.mul_le_mul_right b (Nat.le_of_lt bad)
      have m2 := Nat.mul_le_mul_right t (Nat.le_of_lt bad)
      rw [Nat.mul_assoc,Nat.mul_assoc] at m1 m2
      have m3 := Nat.mul_le_mul_left t (show 2001 ≤ b from hb)
      rw [Nat.mul_comm t 2001,Nat.mul_comm t b] at m3
      have m4 := Nat.mul_le_mul_left b hb
      rw [Nat.mul_comm b 2001] at m4
      omega
    omega
  exact ⟨by omega,lift,by omega⟩

end RectangularH3.U2Jan.CentralWidth
end

/- U2CentralRate -/
section
namespace RectangularH3.U2Jan.CentralRate
variable {a b m D L t r : Nat}

/- Eliminate the rounding of the expected rank and of the block size. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem removeFloors (lo : 5 ≤ a) (hb : 2001 ≤ b) (hl : L+2 = a+b)
    (ha : a ≤ 8) (ht : 5 ≤ t) (rt : t ≤ b)
    (rank : r=(a*b*(L+t)+(2*L+t-1))/(2*L+t)) (size : m=r/a) :
    b ≤ 2*m ∧ b*t < (2*m-b+2)*(2*L+t) ∧
    5*((2*m-b)*(2*L+t)) < 5*(b*t)+2*(2*L+t) ∧ 2*(2*m-b) ≤ t := by
  let x := 2*L+t
  have hx : 0 < x := by unfold x; omega
  have up : r*x ≤ a*b*(L+t)+(x-1) := by
    rw [rank,Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have down : a*b*(L+t)+(x-1) < (r+1)*x := by
    apply (Nat.div_lt_iff_lt_mul hx).mp
    rw [show (a*b*(L+t)+(x-1))/x=r from rank.symm]
    omega
  rw [Nat.add_mul,Nat.one_mul] at down
  have A : r < (m+1)*a := (Nat.div_lt_iff_lt_mul (by omega : 0<a)).mp (by rw [size];omega)
  have B : a*m ≤ r := by rw [size];exact Nat.mul_div_le _ _
  have s : b*(L+t) < (m+1)*x := by
    have k := Nat.mul_lt_mul_of_pos_right A hx
    rw [Nat.mul_comm (m+1) a,Nat.mul_assoc a] at k
    rw [Nat.mul_assoc a b] at down
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    omega
  have z : 5*(m*x) < 5*(b*(L+t))+x := by
    have k := Nat.mul_le_mul_right x B
    rw [Nat.mul_assoc] at k
    rw [Nat.mul_assoc a b] at up
    by_cases cmp : m*x ≤ b*(L+t)
    · omega
    let v := m*x-b*(L+t)
    have hh : m*x=b*(L+t)+v := by unfold v; omega
    rw [hh,Nat.mul_add] at k
    have k' := Nat.mul_le_mul_right v lo
    omega
  have lower : b ≤ 2*m := by
    have tc := Nat.mul_le_mul_left (b-2) ht
    have cp := congrArg (fun u => u*t) (Nat.sub_add_cancel (show 2 ≤ b by omega))
    change (b-2+2)*t=b*t at cp
    rw [Nat.add_mul] at cp
    rw [Nat.mul_comm _ 5] at tc
    have aux : 2*(b*(L+t)) > (b+2)*x := by
      unfold x
      rw [Nat.add_mul,Nat.mul_add b L, Nat.mul_add b (2*L),Nat.mul_left_comm b 2 L]
      omega
    apply Nat.le_of_not_gt
    intro h
    have u := Nat.mul_le_mul_right x (show 2*(m+1) ≤ b+2 by omega)
    rw [Nat.mul_assoc 2] at u
    omega
  have du : b+(2*m-b)=2*m := by omega
  have mul := congrArg (fun n => n*x) du
  change (b+(2*m-b))*x=2*m*x at mul
  rw [Nat.add_mul,Nat.mul_assoc 2] at mul
  have byx : b*x = 2*(b*L)+b*t := by
    unfold x
    rw [Nat.mul_add,Nat.mul_left_comm]
  rw [Nat.mul_add b L t] at s z
  rw [Nat.add_mul,Nat.one_mul] at s
  have strict : 5*((2*m-b)*x) < 5*(b*t)+2*x := by omega
  refine ⟨lower,?_,strict,?_⟩
  · change b*t < (2*m-b+2)*x
    rw [Nat.add_mul]
    omega
  have hh := Nat.mul_le_mul_right t (show 2*b ≤ x by unfold x;omega)
  rw [Nat.mul_assoc,Nat.mul_comm x t] at hh
  by_cases bad : t < 2*(2*m-b)
  · have p := Nat.mul_le_mul_right x (show t+1 ≤ 2*(2*m-b) by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2] at p
    omega
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def mass (a b t : Nat) :=
  (a*b*(a+b-2+t)+(2*(a+b-2)+t-1))/(2*(a+b-2)+t)/a

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem largeSide (lo : 5 ≤ a) (up : a ≤ 8) (hb : 2001 ≤ b) (ht : 5 ≤ t)
    (rt : t ≤ b) (frac : 43*b < 100*t) :
    let m := mass a b t
    let D := 2*m-b
    1175 ≤ m ∧ 350 ≤ D ∧ 175*b ≤ 1000*D ∧ 100*t ≤ 303*D ∧ 297*m ≤ 1000*D ∧
      1000*(D+3) ≤ 504*m := by
  let L := a+b-2
  let m := mass a b t
  let D := 2*m-b
  have hl : L+2 = a+b := by unfold L;omega
  obtain ⟨bd,dn,du,_⟩ := removeFloors lo hb hl up ht rt rfl (show m=_ from rfl)
  have r := CentralWidth.highRate (a:=a) (D:=D) hb rt frac (by omega) dn
  have cap : 3*(b*t) ≤ b*(2*L+t) := by
    have v := Nat.mul_le_mul_left b (show 3*t ≤ 2*L+t by omega)
    rw [Nat.mul_left_comm b 3] at v
    exact v
  have w : 15*D ≤ 5*b+6 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*L+t)
    rw [Nat.add_mul,Nat.mul_assoc 5,Nat.mul_assoc 15]
    unfold D
    omega
  change 1175 ≤ m ∧ 350 ≤ D ∧ 175*b ≤ 1000*D ∧ 100*t ≤ 303*D ∧ 297*m ≤ 1000*D ∧
    1000*(D+3) ≤ 504*m
  unfold D at *
  omega
end RectangularH3.U2Jan.CentralRate
end

/- U2CentralWindow -/
section
namespace RectangularH3.U2Jan.CentralRate
variable {a b m D L t : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem shortWindow (hb : 2001 ≤ b) (hl : L ≤ b+6)
    (dn : b*t < (D+2)*(2*L+t)) (hd : D < 260) : t < 610 := by
  have k := Nat.mul_le_mul_right (2*L+t) (show D+2 ≤ 261 by omega)
  by_cases bad : 610 ≤ t
  · have u := Nat.mul_le_mul_left (b-261) bad
    have q := congrArg (fun x => x*t) (Nat.sub_add_cancel (show 261 ≤ b by omega))
    change (b-261+261)*t=b*t at q
    rw [Nat.add_mul] at q
    rw [Nat.mul_comm _ 610] at u
    omega
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem separation (lo : b ≤ L) (hd : 260 ≤ D)
    (du : 5*(D*(2*L+t)) < 5*(b*t)+2*(2*L+t)) (tt : 2*D ≤ t)
    (window : b ≤ 19225 ∨ b < 4*t+540) : 2*D+7 ≤ t := by
  apply Nat.le_of_not_gt
  intro bad
  have bb : b ≤ 19225 ∨ b < 8*D+564 := by omega
  have le := Nat.mul_le_mul_left (5*D-2) (show 2*b+t ≤ 2*L+t by omega)
  have aux : (5*D-2)*(2*L+t) < 5*(b*t) := by
    have k := congrArg (fun x => x*(2*L+t)) (Nat.sub_add_cancel (show 2 ≤ 5*D by omega))
    change (5*D-2+2)*(2*L+t) = 5*D*(2*L+t) at k
    rw [Nat.add_mul,Nat.mul_assoc 5] at k
    omega
  have step := Nat.lt_of_le_of_lt le aux
  have plus := Nat.mul_le_mul_left b (show 5*t ≤ 2*(5*D-2)+34 by omega)
  rw [Nat.mul_left_comm b 5,Nat.mul_add,Nat.mul_comm b 34,Nat.mul_left_comm b 2,Nat.mul_comm b (5*D-2)] at plus
  rw [Nat.mul_add,Nat.mul_left_comm _ 2] at step
  have price := Nat.mul_le_mul_right t (show 1298 ≤ 5*D-2 by omega)
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem window (lo : 5 ≤ a) (up : a ≤ 8) (hb : 2001 ≤ b) (ht : 5 ≤ t) (rt : t ≤ b)
    (active : 19226 ≤ b → b < 4*t+540) :
    let D := 2*mass a b t-b
    (b ≤ 19225 ∧ t < 610 ∧ D < 260) ∨ (260 ≤ D ∧ 2*D+7 ≤ t) := by
  let L := a+b-2
  have hl : L+2=a+b := by unfold L;omega
  obtain ⟨_,dn,du,tt⟩ := removeFloors lo hb hl up ht rt rfl (show mass a b t=_ from rfl)
  dsimp only
  by_cases hd : 2*mass a b t-b<260
  · have cut := shortWindow hb (by omega : L ≤ b+6) dn hd
    exact .inl ⟨by omega,cut,hd⟩
  exact .inr ⟨by omega,separation (by omega : b ≤ L) (by omega) du tt (by omega)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem smallSide (lo : 5 ≤ a) (up : a ≤ 8) (hb : 2001 ≤ b) (ht : 5 ≤ t)
    (frac : 100*t ≤ 43*b) :
    let m := mass a b t
    let D := 2*m-b
    1000 ≤ m ∧ 1000*(D+2) ≤ 304*m ∧ 69*m ≤ 100*(b-m-1) ∧
    100*(t-D+6) ≤ 45*m := by
  let L := a+b-2
  let m := mass a b t
  let D := 2*m-b
  have hl : L+2=a+b := by unfold L;omega
  obtain ⟨bd,dn,du,tt⟩ := removeFloors lo hb hl up ht (by omega) rfl (show m=_ from rfl)
  have cap : 243*(b*t) ≤ 43*(b*(2*L+t)) := by
    have v := Nat.mul_le_mul_left b (show 243*t ≤ 43*(2*L+t) by omega)
    rw [Nat.mul_left_comm b 243,Nat.mul_left_comm b 43] at v
    exact v
  have w : 1215*D ≤ 215*b+486 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*L+t)
    rw [Nat.add_mul,Nat.mul_assoc 215,Nat.mul_assoc 1215]
    unfold D
    omega
  have v : 100*t ≤ 244*(D+2) := by
    have u := Nat.mul_le_mul_left (D+2) (show 100*(2*L+t) ≤ 244*b by omega)
    rw [Nat.mul_left_comm (D+2) 100, Nat.mul_left_comm (D+2) 244, Nat.mul_comm (D+2) b] at u
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
    rw [Nat.mul_left_comm b 100,Nat.mul_left_comm b 244]
    unfold D at *
    omega
  change 1000 ≤ m ∧ 1000*(D+2) ≤ 304*m ∧ 69*m ≤ 100*(b-m-1) ∧ 100*(t-D+6) ≤ 45*m
  unfold D at *
  omega
end RectangularH3.U2Jan.CentralRate
end

/- U2CentralTransfer -/
section
namespace RectangularH3.U2Jan.CentralTransfer
open CentralPlan CentralRate
variable {a b m D t L : Nat} {T : Table}

/- The same bound suffices for the small-a exception of (86) and mode II of (85). -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mid (lo : 5 ≤ a) (up : a ≤ 8) (hb : 2001 ≤ b) (ht : 5 ≤ t)
    (frac : 100*t ≤ 93*b) :
    let m := mass a b t
    let D := 2*m-b
    2*D+47 < m ∧ t-D+6+54 ≤ m := by
  let L := a+b-2
  let m := mass a b t
  let D := 2*m-b
  have hl : L+2=a+b := by unfold L;omega
  obtain ⟨bd,dn,du,tt⟩ := removeFloors lo hb hl up ht (by omega) rfl (show m=_ from rfl)
  have cap : 293*(b*t) ≤ 93*(b*(2*L+t)) := by
    have v := Nat.mul_le_mul_left b (show 293*t ≤ 93*(2*L+t) by omega)
    rw [Nat.mul_left_comm b 293,Nat.mul_left_comm b 93] at v
    exact v
  have w : 1465*D ≤ 465*b+586 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*L+t)
    rw [Nat.add_mul,Nat.mul_assoc 465,Nat.mul_assoc 1465]
    unfold D
    omega
  have v : 100*t ≤ 294*(D+2) := by
    have u := Nat.mul_le_mul_left (D+2) (show 100*(2*L+t) ≤ 294*b by omega)
    rw [Nat.mul_left_comm (D+2) 100, Nat.mul_left_comm (D+2) 294, Nat.mul_comm (D+2) b] at u
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
    rw [Nat.mul_left_comm b 100,Nat.mul_left_comm b 294]
    unfold D at *
    omega
  change 2*D+47 < m ∧ t-D+6+54 ≤ m
  unfold D at *
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem top (lo : 5 ≤ a) (up : a ≤ 8) (hb : 2001 ≤ b) (ht : 5 ≤ t)
    (rt : t ≤ b) (frac : 93*b < 100*t) :
    let m := mass a b t
    47*m ≤ 100*(2*m-b) := by
  let L := a+b-2
  let m := mass a b t
  let D := 2*m-b
  have hl : L+2=a+b := by unfold L;omega
  obtain ⟨bd,dn,_,_⟩ := removeFloors lo hb hl up ht rt rfl (show m=_ from rfl)
  have u := Nat.mul_le_mul_left (D+2) (show 100*(2*L+t) ≤ 301*b by omega)
  rw [Nat.mul_left_comm (D+2) 100, Nat.mul_left_comm (D+2) 301, Nat.mul_comm (D+2) b] at u
  have w : 100*t ≤ 301*(D+2) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b)
    rw [Nat.mul_left_comm b 100,Nat.mul_left_comm b 301]
    unfold D at *
    omega
  change 47*m ≤ 100*D
  unfold D at *
  omega

/- Inputs independent of the shift, quotients, remainders and gates. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Raw (T : Table) (a b t m D : Nat) : Prop extends Shape T a m D where
  width : ∀ i, i < a → 8*T.C i ≤ 7*(2*b+t+4)+32
  bounds : ∀ i, i < a → b ≤ T.K i+m+1 ∧ T.K i+m ≤ b ∧
    t-D+1 ≤ T.l i ∧ T.l i ≤ t-D+6 ∧
    (a-2)*m ≤ T.N i ∧ T.N i ≤ (a-2)*(m+1) ∧ 5*T.sigma i ≤ 2*(a+b-2)+t+5
  neighbor : ∀ i, i < a → let j := T.prev i
    T.d i ≤ T.d j+1 ∧ T.K i+T.d j ≤ T.M j+1
  triple : ∀ i, i < a → 7 ≤ a →
    T.d i < T.K i ∧ T.d (T.prev i) < T.K i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem transfer (hb : 2001 ≤ b) (ht : 5 ≤ t) (rt : t ≤ b)
    (active : 19226 ≤ b → b < 4*t+540) (short : a ≤ 6 → 100*t ≤ 93*b)
    (size : m = mass a b t) (deficit : D = 2*m-b) (h : Raw T a b t m D) :
    (b ≤ 19225 ∧ t < 610 ∧ D < 260) ∨
    Checks73 T a m D (D*(m/2)) ∨
    (∃ z, z ≤ 120 ∧ z%15=0 ∧ ChecksRep T a z) := by
  obtain ⟨lo,up⟩ := h.order
  have hl : a+b-2+2=a+b := by omega
  obtain ⟨bd,_,_,tt⟩ := removeFloors lo hb hl up ht rt rfl size
  have win := window lo up hb ht rt active
  dsimp only at win
  rw [←size,←deficit] at win
  rcases win with sm|⟨ge,sep⟩
  · exact .inl sm
  right
  by_cases frac : 100*t ≤ 43*b
  · left
    obtain ⟨hm,cap,bK,bl⟩ := smallSide lo up hb ht frac
    rw [←size] at hm cap bK bl
    refine lowPlan ⟨h.toShape,⟨hm,ge,by omega⟩,?_,?_⟩
    · exact fun i hi => CentralWidth.low hm bd frac (h.width i hi)
    intro i hi
    obtain ⟨k,_,ll,lh,n,_,s⟩ := h.bounds i hi
    have u := Nat.mul_le_mul_right m (show 3 ≤ a-2 by omega)
    omega
  right
  obtain ⟨hm,hd,db,td,low,high⟩ := largeSide lo up hb ht rt (by omega)
  rw [←size] at hm hd db td low high
  have middle (small : 100*t ≤ 93*b) : 2*D+47 < m ∧ t-D+6+54 ≤ m := by
    have w := mid lo up hb ht small
    dsimp only at w
    rw [←size,←deficit] at w
    exact w
  refine highPlan (m:=m) (D:=D) ⟨h.toShape,⟨hm,by omega,by omega,by omega⟩,?_,?_,?_,?_,?_⟩
  · exact fun i hi => CentralWidth.high (by omega) (by omega) (by omega) (h.width i hi)
  · intro i hi
    obtain ⟨_,k,ll,_,n,nu,s⟩ := h.bounds i hi
    refine ⟨by omega,?_,n,nu,by omega⟩
    have dn := (removeFloors lo hb hl up ht rt rfl size).2.2.1
    rw [←deficit] at dn
    have v : 243*(5*D-2) < 500*t := by
      apply Nat.lt_of_mul_lt_mul_left (a:=b)
      rw [Nat.mul_left_comm b 243,Nat.mul_left_comm b 500, Nat.mul_comm b (5*D-2)]
      have aux := Nat.mul_le_mul_left (5*D-2) (show 243*b ≤ 100*(2*(a+b-2)+t) by omega)
      rw [Nat.mul_left_comm (5*D-2) 243,Nat.mul_left_comm (5*D-2) 100,
        Nat.sub_mul (5*D) _ (2*(a+b-2)+t),Nat.mul_assoc 5] at aux
      have mulpos : 0 < b*t := Nat.mul_pos (by omega) (by omega)
      omega
    omega
  · intro i hi
    obtain ⟨d1,add⟩ := h.neighbor i hi
    refine ⟨?_,?_,d1,add⟩
    · by_cases big : 7 ≤ a
      · exact (h.triple i hi big).1
      have u := middle (short (by omega))
      have x := (h.source i hi).2.2.2
      have k := (h.bounds i hi).1
      omega
    by_cases big : 7 ≤ a
    · exact (h.triple i hi big).2
    have u := middle (short (by omega))
    have x := (h.source _ (h.prev i hi)).2.2.2
    have k := (h.bounds i hi).1
    omega
  · intro i hi
    obtain ⟨k,k',_,l,_⟩ := h.bounds i hi
    by_cases v : 100*t ≤ 93*b
    · have u := middle v
      have x := (h.source i hi).2.2.2
      exact .inl ⟨by omega,by omega⟩
    have w := top lo up hb ht rt (by omega)
    dsimp only at w
    rw [←size,←deficit] at w
    have x := (h.source _ (h.prev i hi)).2.2.1
    have g : 7 ≤ a := by
      by_cases h6 : a ≤ 6
      · exact False.elim (v (short h6))
      omega
    exact .inr ⟨by omega,by omega,by omega⟩
  · intro i hi a6
    have u := middle (short a6)
    have l := (h.bounds i hi).2.2.2.1
    omega
end RectangularH3.U2Jan.CentralTransfer
end

/- U2CentralRounding -/
section
namespace RectangularH3.U2Jan.CentralRounding
variable {a b c L r E s p i : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def M (a p i : Nat) := (i+1)*p/a-i*p/a
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def rem (a p i : Nat) := i*p%a
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def nextD (a b r i : Nat) := M a r i+M a r (i+1)-b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cycle (ha : 0<a) (p i : Nat) :
    M a p (i+a)=M a p i ∧ rem a p (i+a)=rem a p i := by
  unfold M rem
  rw [show i+a+1=i+1+a by omega,Nat.add_mul (i+1),Nat.add_mul i a,
      Nat.add_mul_div_left _ _ ha,Nat.add_mul_div_left _ _ ha,Nat.add_mul_mod_self_left]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rem_lt (ha : 0<a) (p i : Nat) : rem a p i < a := Nat.mod_lt _ ha

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem step (a p i : Nat) : rem a p (i+1)+a*M a p i=rem a p i+p := by
  have up := Nat.div_le_div_right (Nat.mul_le_mul_right p (show i ≤ i+1 by omega)) (c:=a)
  have k := Nat.div_add_mod (i*p) a
  have l := Nat.div_add_mod ((i+1)*p) a
  have cnt := Nat.mul_le_mul_left a up
  have w : (i+1)*p=i*p+p := Nat.succ_mul i p
  unfold rem M
  rw [Nat.mul_sub]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem range (ha : 0<a) (p i : Nat) : p/a ≤ M a p i ∧ M a p i ≤ p/a+1 := by
  have eq := step a p i
  have q := Nat.div_add_mod p a
  have u := rem_lt ha p i
  have v := rem_lt ha p (i+1)
  have w := Nat.mod_lt p ha
  constructor
  · apply Nat.le_of_not_gt
    intro h
    have z := Nat.mul_le_mul_left a h
    rw [Nat.mul_succ] at z
    omega
  apply Nat.le_of_not_gt
  intro h
  have z := Nat.mul_le_mul_left a h
  rw [Nat.mul_succ, Nat.mul_succ] at z
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem boundSigma (ha : 5 ≤ a) (hs : s < 2*L+p) (i : Nat) :
    5*M a s i ≤ 2*L+p+5 := by
  have u := (range (show 0<a by omega) s i).2
  have v := Nat.mul_le_mul_right (s/a) ha
  have w := Nat.mul_div_le s a
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pair (ha : 0<a) (p i : Nat) :
    M a p i + M a p (i+1) ≤ M a p (i+1) + M a p (i+2) + 1 := by
  have z := range ha p i
  have w := range ha p (i+2)
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complementAux (ha : 0<a) (sum : r+E=a*b) (i : Nat) :
    i*r/a + (i*E+(a-1))/a = i*b := by
  have eq : i*r+i*E = a*(i*b) := by rw [←Nat.mul_add,sum,Nat.mul_left_comm]
  have h := Nat.div_add_mod (i*r) a
  have k := Nat.div_add_mod (i*E+(a-1)) a
  have u := Nat.mod_lt (i*r) ha
  have v := Nat.mod_lt (i*E+(a-1)) ha
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [Nat.mul_add]
  have interior : ∀ x y : Nat, a*x < a*y → a*x+a ≤ a*y := by
    intro x y l
    have w := Nat.mul_le_mul_left a (Nat.lt_of_mul_lt_mul_left l)
    rw [Nat.mul_succ] at w
    exact w
  have lo := interior (i*r/a+(i*E+(a-1))/a) (i*b)
  have hi := interior (i*b) (i*r/a+(i*E+(a-1))/a)
  rw [Nat.mul_add] at lo hi
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complement (ha : 0<a) (sum : r+E=a*b) (i : Nat) :
    M a r i + CentralGap.K a E i = b := by
  have hi := complementAux ha sum i
  have hn := complementAux ha sum (i+1)
  rw [show (i+1)*b=i*b+b from Nat.succ_mul i b] at hn
  have k := Nat.div_le_div_right (Nat.mul_le_mul_right r (show i ≤ i+1 by omega)) (c:=a)
  have v := Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right E (show i ≤ i+1 by omega)) (a-1)) (c:=a)
  unfold M CentralGap.K
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rounded (ha : 5 ≤ a) (hb : 2001 ≤ b) (hl : L+2=a+b)
    (rank : r=(a*b*c+(L+c-1))/(L+c)) (defE : E=a*b*L/(L+c))
    (defS : s=r*(L+c)-a*b*c) :
    r+E=a*b ∧ s < L+c ∧ s+a*b*c+2*r=r*(a+b+c) := by
  have pos : 0<L+c := by omega
  have k := Nat.div_add_mod (a*b*c+(L+c-1)) (L+c)
  have u := Nat.mod_lt (a*b*c+(L+c-1)) pos
  rw [←rank,Nat.mul_comm (L+c)] at k
  have l := Nat.div_add_mod (a*b*L) (L+c)
  have v := Nat.mod_lt (a*b*L) pos
  rw [←defE,Nat.mul_comm (L+c)] at l
  have eq : a*b*(L+c)=a*b*L+a*b*c := Nat.mul_add _ _ _
  have h := congrArg (fun x => r*x) (show L+c+2=a+b+c by omega)
  change r*(L+c+2)=r*(a+b+c) at h
  rw [Nat.mul_add r (L+c),Nat.mul_comm r 2] at h
  refine ⟨?_,by omega,by omega⟩
  by_cases y : r+E < a*b
  · have z := Nat.mul_le_mul_right (L+c) y
    rw [Nat.succ_mul,Nat.add_mul] at z
    omega
  by_cases y' : a*b < r+E
  · have z := Nat.mul_le_mul_right (L+c) y'
    rw [Nat.succ_mul,Nat.add_mul] at z
    omega
  omega
end RectangularH3.U2Jan.CentralRounding
end

/- U2CentralPrimitive -/
section
namespace RectangularH3.U2Jan.CentralPrimitive
open CentralWidth
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem core (a b c t D r m s K l N d sg x y z i j k n f g u v w : Int)
 (dd : b+D=2*m) (cc : c+2=a+b+t) (ss : s+a*b*c+2*r=r*(a+b+c))

 (xx : x=m+D) (yy : y+1=b) (zz : z+2*D+3=m+t+a)
 (kk : K+(m+w)=b) (ll : l+(m+v)+(m+w)=c) (nn : N+(m+v)+(m+w)=r) (dp : d=D+u+v)
 (ii : j+a*(m+u)=i+r) (jj : k+a*(m+v)=j+r) (kk2 : n+a*(m+w)=k+r)
 (gg : g+a*sg=f+s)
 (e1 : u*u=u) (e2 : w*w=w) :
 a*(N+(m+u)*d)+f+x*j+y*k+z*n+a*(v+w+v*w) =
 a*(K*l+sg)+g+x*i+y*j+z*k+a*(u+v+u*v) := by
  have gn : g=f+s-a*sg := by omega
  have ln : n=k+r-a*(m+w) := by omega
  have lq : k=j+r-a*(m+v) := by omega
  have lj : j=i+r-a*(m+u) := by omega
  have sn : s=r*(a+b+c)-(a*b*c)-2*r := by omega
  have kn : K=b-(m+w) := by omega
  have cn : c=a+b+t-2 := by omega
  have bn : b=2*m-D := by omega
  have ll' : l=c-(m+v)-(m+w) := by omega
  have nn' : N=r-(m+v)-(m+w) := by omega
  have yn : y=b-1 := by omega
  have zn : z=m+t+a-2*D-3 := by omega
  rw [gn,ln,lq,lj,sn,kn,ll',nn',yn,zn,dp,xx,cn,bn]
  clear gn ln lq lj sn kn cn bn ll' nn' yn zn dd cc ss xx yy zz kk ll nn dp ii jj kk2 gg
  grind -lia only
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem coreNat (a b c t D r m s K l N d sg x y z i j k n f g u v w : Nat)
 (dd : b+D=2*m) (cc : c+2=a+b+t) (ss : s+a*b*c+2*r=r*(a+b+c))

 (xx : x=m+D) (yy : y+1=b) (zz : z+2*D+3=m+t+a)
 (kk : K+(m+w)=b) (ll : l+(m+v)+(m+w)=c) (nn : N+(m+v)+(m+w)=r) (dp : d=D+u+v)
 (ii : j+a*(m+u)=i+r) (jj : k+a*(m+v)=j+r) (kk2 : n+a*(m+w)=k+r)
 (gg : g+a*sg=f+s)
 (e1 : u*u=u) (e2 : w*w=w) :
 a*(N+(m+u)*d)+f+x*j+y*k+z*n+a*(v+w+v*w) =
 a*(K*l+sg)+g+x*i+y*j+z*k+a*(u+v+u*v) := by
  have c1 : ((1:Nat):Int)=1 := rfl
  have c2 : ((2:Nat):Int)=2 := rfl
  have c3 : ((3:Nat):Int)=3 := rfl
  apply Int.natCast_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul]
  exact core a b c t D r m s K l N d sg x y z i j k n f g u v w
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) dd)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) cc)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) ss)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) xx)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) yy)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) zz)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) kk)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) ll)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) nn)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) dp)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) ii)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) jj)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) kk2)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) gg)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) e1)
    (by simpa only [Int.natCast_add, Int.natCast_mul, c1, c2, c3] using congrArg (fun n : Nat => (n : Int)) e2)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def reserve (a x y z i j k e s : Nat) :=
  weight a x y z (a-1-i) (a-1-j) (a-1-k) (3-e) + s

variable {a b c t x y z m D r s i j k n e f g u v w : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem reserve_sum (hi : i<a) (hj : j<a) (hk : k<a) (he : e≤3) :
    reserve a x y z i j k e s + weight a x y z i j k e =
      weight a x y z (a-1) (a-1) (a-1) 3 + s := by
  have i1 := congrArg (fun h => x*h) (show a-1-i+i=a-1 by omega)
  have j1 := congrArg (fun h => y*h) (show a-1-j+j=a-1 by omega)
  have k1 := congrArg (fun h => z*h) (show a-1-k+k=a-1 by omega)
  have e1 := congrArg (fun h => a*h) (show 3-e+e=3 by omega)
  simp only [Nat.mul_add] at i1 j1 k1 e1
  unfold reserve weight
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem reserve_width (ha : 5 ≤ a) (hu : a ≤ 8)
    (total : x+y+z = 2*b+t+a-4) (hs : s<a) :
    8*(reserve a x y z i j k e s/a) ≤ 7*(2*b+t+4)+32 := by
  let Z := reserve a x y z i j k e s
  refine width (i:=0) (j:=0) (k:=0) (e:=0)
    (i':=a-1-i) (j':=a-1-j) (k':=a-1-k) (e':=3-e) (s':=Z%a)
    ha hu total (by omega) (by omega) (by omega) (by omega) hs ?_
  rw [show weight a x y z 0 0 0 0 = 0 by simp [weight],Nat.add_zero]
  exact Nat.div_add_mod Z a

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem bonus (hv : v≤1) (hw : w≤1) : v+w+v*w ≤ 3 := by
  have z := Nat.mul_le_mul hv hw
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem recurrence {K l N d sg : Nat} (ha : 5 ≤ a)
    (dd : b+D=2*m) (cc : c+2=a+b+t) (ss : s+a*b*c+2*r=r*(a+b+c))
    (xx : x=m+D) (yy : y+1=b) (zz : z+2*D+3=m+t+a)
    (kk : K+(m+w)=b) (ll : l+(m+v)+(m+w)=c) (nn : N+(m+v)+(m+w)=r) (dp : d=D+u+v)
    (ii : j+a*(m+u)=i+r) (jj : k+a*(m+v)=j+r) (kk2 : n+a*(m+w)=k+r)
    (gg : g+a*sg=f+s)
    (hu : u≤1) (hv : v≤1) (hw : w≤1)
    (hi : i<a) (hj : j<a) (hk : k<a) (hn : n<a) :
    N+(m+u)*d+reserve a x y z i j k (u+v+u*v) f / a =
      K*l+sg+reserve a x y z j k n (v+w+v*w) g / a := by
  have z1 := reserve_sum (x:=x) (y:=y) (z:=z) (s:=f) hi hj hk (bonus hu hv)
  have z2 := reserve_sum (x:=x) (y:=y) (z:=z) (s:=g) hj hk hn (bonus hv hw)
  have bit (q : Nat) (hq : q≤1) : q*q=q := by
    rcases (show q=0 ∨ q=1 by omega) with rfl|rfl <;> decide
  have eq := coreNat a b c t D r m s K l N d sg x y z i j k n f g u v w
    dd cc ss xx yy zz kk ll nn dp ii jj kk2 gg (bit u hu) (bit w hw)
  unfold weight at z1 z2
  have p : 0 < a := by omega
  have h : reserve a x y z i j k (u+v+u*v) f + a*(N+(m+u)*d) =
      reserve a x y z j k n (v+w+v*w) g + a*(K*l+sg) := by omega
  have H := congrArg (fun n => n/a) h
  simp only [Nat.add_mul_div_left _ _ p] at H
  omega
end RectangularH3.U2Jan.CentralPrimitive
end

/- U2CentralCycle -/
section
namespace RectangularH3.U2Jan.CentralCycle
open CentralRounding CentralPlan CentralPrimitive CentralTransfer
variable {a b c L t m D r E s i : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def back (a i : Nat) := if i=0 then a-1 else i-1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem back_lt (ha : 0<a) (hi : i<a) : back a i < a := by
  unfold back
  split <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rewind (ha : 0<a) (p i k : Nat) :
    M a p (back a i+(k+1))=M a p (i+k) ∧ rem a p (back a i+(k+1))=rem a p (i+k) := by
  by_cases h : i=0
  · rw [show back a i+(k+1) = i+k+a by simp [back,h];omega]
    exact cycle ha _ _
  rw [show back a i+(k+1) = i+k by simp [back,h];omega]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem others (ha : 5≤a) (hm : m=r/a) (i : Nat) :
    let N := r-(M a r i+M a r (i+1))
    N+(M a r i+M a r (i+1))=r ∧ (a-2)*m ≤ N ∧ N ≤ (a-2)*(m+1) := by
  have hp : 0<a := by omega
  have q := Nat.div_add_mod r a
  have u := Nat.mod_lt r hp
  have x := step a r i
  have y := step a r (i+1)
  have j := rem_lt hp r i
  have k := rem_lt hp r (i+1+1)
  have l := range hp r i
  have z := range hp r (i+1)
  have hi := Nat.mul_le_mul_right m (show 2≤a by omega)
  rw [hm] at hi ⊢
  have w : ∃ v, v ≤ 2 ∧ M a r i+M a r (i+1) = 2*(r/a)+v := by
    exact ⟨M a r i+M a r (i+1)-2*(r/a),by omega,by omega⟩
  obtain ⟨v,lim,eq⟩ := w
  have h := congrArg (fun j => a*j) eq
  simp only [Nat.mul_add, Nat.mul_left_comm a 2] at h
  dsimp only
  rw [Nat.mul_succ (a-2),Nat.sub_mul]
  have hv : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hv with rfl|rfl|rfl <;> simp only [Nat.mul_zero,Nat.mul_one,Nat.mul_comm a 2] at h <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def bit (a r m i : Nat) := M a r i-m
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def valC (a b t r s m D i : Nat) :=
  let v := bit a r m (i+1)
  let w := bit a r m (i+2)
  reserve a (m+D) (b-1) (m+t+a-(2*D+3))
    (rem a r (i+1)) (rem a r (i+2)) (rem a r (i+3)) (v+w+v*w) (rem a s (i+3)) / a

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tab (a b c t r s m D : Nat) : Table where
  prev := back a
  M := M a r
  d := nextD a b r
  C := valC a b t r s m D
  K i := b-M a r (i+2)
  l i := c-(M a r (i+1)+M a r (i+2))
  N i := r-(M a r (i+1)+M a r (i+2))
  sigma i := M a s (i+2)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem preC (ha : 0<a) (b t r s m D i : Nat) :
    valC a b t r s m D (back a i) =
    reserve a (m+D) (b-1) (m+t+a-(2*D+3))
    (rem a r i) (rem a r (i+1)) (rem a r (i+2))
    (bit a r m i+bit a r m (i+1)+bit a r m i*bit a r m (i+1)) (rem a s (i+2)) / a := by
  unfold valC bit
  dsimp only
  rw [(rewind ha r i 0).1,(rewind ha r i 1).1,(rewind ha r i 0).2,
    (rewind ha r i 1).2,(rewind ha r i 2).2,(rewind ha s i 2).2]
  simp only [Nat.add_zero]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Params (a b c t r s m D : Nat) : Prop where
  lo : 5≤a
  up : a≤8
  hb : 2001≤b
  size : m=r/a
  dd : b+D=2*m
  cc : c+2=a+b+t
  rt : t≤b
  dt : 2*D≤t
  ss : s+a*b*c+2*r=r*(a+b+c)
  bound : s<2*(a+b-2)+t
  deficit : r+a*b*(a+b-2)/(a+b-2+c)=a*b
  upper : c+6≤2*(a+b-2)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem balance (h : Params a b c t r s m D) (i : Nat) :
    let T := tab a b c t r s m D
    T.N i+T.M i*T.d i+T.C (T.prev i)=T.K i*T.l i+T.sigma i+T.C i := by
  have lo := h.lo
  have hb := h.hb
  have rt := h.rt
  have dt := h.dt
  have cc := h.cc
  have dd := h.dd
  have hp : 0<a := by omega
  have bits (k : Nat) : M a r k = m+bit a r m k ∧ bit a r m k ≤ 1 := by
    have z := range hp r k
    rw [←h.size] at z
    unfold bit
    omega
  obtain ⟨eu,hu⟩ := bits i
  obtain ⟨ev,hv⟩ := bits (i+1)
  obtain ⟨ew,hw⟩ := bits (i+2)
  have n := (others h.lo h.size (i+1)).1
  rw [show i+1+1=i+2 from rfl] at n
  have e1 := step a r i
  have e2 := step a r (i+1)
  have e3 := step a r (i+2)
  rw [eu] at e1
  rw [ev] at e2
  rw [ew] at e3
  dsimp only [tab]
  rw [preC hp,eu]
  apply recurrence lo dd cc h.ss rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold nextD;omega) e1 e2 e3 (step a s (i+2)) hu hv hw
    (rem_lt hp _ _) (rem_lt hp _ _) (rem_lt hp _ _) (rem_lt hp _ _)

end RectangularH3.U2Jan.CentralCycle
end

/- U2CentralActual -/
section
namespace RectangularH3.U2Jan.CentralCycle
open CentralRounding CentralPlan CentralPrimitive CentralTransfer CentralRate
variable {a b c L t m D r E s i : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gaps (h : Params a b c t r s m D) (big : 7≤a) (i : Nat) :
    nextD a b r i < b-M a r (i+2) ∧ nextD a b r i < b-M a r (i+3) := by
  have hu := h.up
  have hp : 0<a := by omega
  have u := complement hp h.deficit i
  have v := complement hp h.deficit (i+1)
  have w := complement hp h.deficit (i+2)
  have z := complement hp h.deficit (i+3)
  have q := h.dd
  have f := (range hp r i).1
  have g := (range hp r (i+1)).1
  rw [←h.size] at f g
  unfold nextD
  obtain ⟨gg,gg'⟩ := CentralGap.three (by omega : a=7 ∨ a=8)
    (CentralGap.margin (by omega : a=7 ∨ a=8) h.hb (by omega : a+b-2+2=a+b) h.upper rfl) i
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem raw (h : Params a b c t r s m D) : Raw (tab a b c t r s m D) a b t m D := by
  have ha := h.lo
  have hu := h.up
  have hb := h.hb
  have rt := h.rt
  have dt := h.dt
  have dd := h.dd
  have cc := h.cc
  have hp : 0<a := by omega
  have bound (k : Nat) : m ≤ M a r k ∧ M a r k ≤ m+1 := by
    rw [h.size]
    exact range hp _ _
  refine ⟨⟨⟨ha,hu⟩,?_,fun _ j => back_lt hp j,fun i _ => balance h i⟩,?_,?_,?_,?_⟩
  · intro i _
    dsimp only [tab,nextD]
    have u := bound i
    have v := bound (i+1)
    omega
  · intro i _
    dsimp only [tab,valC]
    apply reserve_width ha hu (by omega) (rem_lt hp _ _)
  · intro i _
    dsimp only [tab]
    have u := bound (i+1)
    have v := bound (i+2)
    have p := others ha h.size (i+1)
    dsimp only at p
    rw [show i+1+1=i+2 from rfl] at p
    exact ⟨by omega,by omega,by omega,by omega,p.2.1,p.2.2,boundSigma ha h.bound _⟩
  · intro i _
    dsimp only [tab,nextD]
    rw [(rewind hp r i 0).1]
    simp only [Nat.add_zero]
    have u := bound i
    have v := bound (i+1)
    have w := bound (i+2)
    have x := bound (back a i)
    omega
  intro i _ big
  dsimp only [tab]
  have q := (gaps h big (back a i)).2
  rw [(rewind hp r i 2).1] at q
  exact ⟨(gaps h big i).1,q⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gridEdge (ha : 5 ≤ a) (up : a ≤ 6) (hb : 2001 ≤ b)
    (hl : L+2=a+b) (large : 93*b < 100*t) (floor : E=a*b*L/(L+(L+t))) :
    (a=5 ∧ 5*(E-L)≤4*b+8) ∨ (a=6 ∧ 20*(E-L)≤21*L) := by
  have x := Nat.mul_le_mul_left E (show 2928*L ≤ 1000*(L+(L+t)) by omega)
  rw [Nat.mul_left_comm E 2928, Nat.mul_left_comm E 1000, Nat.mul_comm E (L+(L+t))] at x
  have y : (L+(L+t))*E ≤ a*b*L := by rw [floor]; exact Nat.mul_div_le _ _
  have z : 2928*E ≤ 1000*(a*b) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<L)
    rw [Nat.mul_assoc 2928, Nat.mul_assoc 1000]
    omega
  rcases (show a=5 ∨ a=6 by omega) with rfl|rfl <;> omega

/- All input parameters except the three box coordinates are computed. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def instanceTable (a b t : Nat) :=
  let L := a+b-2
  let c := L+t
  let r := (a*b*c+(2*L+t-1))/(2*L+t)
  let m := r/a
  tab a b c t r (r*(L+c)-a*b*c) m (2*m-b)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem actual (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (ht : 5≤t)
    (upper : t+6≤a+b-2) (active : 19226≤b → b<4*t+540) :
    let L := a+b-2
    let m := mass a b t
    let D := 2*m-b
    let d := a*b*L/(L+(L+t))-L
    let T := instanceTable a b t
    ((a=5 ∧ 5*d≤4*b+8) ∨ (a=6 ∧ 20*d≤21*L)) ∨
    (b ≤ 19225 ∧ t < 610 ∧ D < 260) ∨
    Checks73 T a m D (D*(m/2)) ∨ (∃ z, z ≤ 120 ∧ z%15=0 ∧ ChecksRep T a z) := by
  let L := a+b-2
  let c := L+t
  let r := (a*b*c+(2*L+t-1))/(2*L+t)
  let m := r/a
  let D := 2*m-b
  let s := r*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := rfl
  have rt : t≤b := by unfold L at *;omega
  by_cases short : a≤6 → 100*t≤93*b
  · right
    have rr : r=(a*b*c+(L+c-1))/(L+c) := by
      rw [show L+c=2*L+t by omega]
    obtain ⟨deficit,bd,ss⟩ := rounded lo hb hl rr rfl (show s=_ from rfl)
    obtain ⟨pos,_,_,dt⟩ := removeFloors lo hb hl up ht rt rfl (show m=_ from rfl)
    have dl : b+D=2*m := by unfold D;omega
    have hh : Params a b c t r s m D :=
      ⟨lo,up,hb,rfl,dl,by omega,rt,dt,ss,by omega,deficit,by unfold L at *;omega⟩
    exact transfer hb ht rt active short rfl rfl (raw hh)
  left
  exact gridEdge lo (by omega) hb hl (by omega) rfl

end RectangularH3.U2Jan.CentralCycle
end

/- U2CertificateScope -/
section
/- Arithmetic domain used for exact rank certificates. No project axioms.
   The bounds below are supersets: a listing of prior exclusion tests is not needed. -/
namespace RectangularH3.U2Jan.CertificateScope
variable {a b c L d E r : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def rank (a b c : Nat) := (a*b*c+(a+b-2+c-1))/(a+b-2+c)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def last (a b r : Nat) := min ((a-1)*(b-1)-1) (r*(a+b-2)/(a*b-r))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def middle (a b c E : Nat) : Prop :=
  let L := a+b-2
  5≤a ∧ a≤8 ∧ 41≤b ∧ L+5≤c ∧ c+6≤2*L ∧ E≤3*b ∧
    (L+b≤E ∨ (a=5 ∧ 4*b+8<5*(E-L)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def limit (a : Nat) : Nat :=
  if 12≤a then 56 else if a=6 then 70 else if a=7 then 182 else 97

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def edgeSeven (a b E : Nat) : Prop :=
  a=7 → 96≤b →
    (E=2*b+9 ∧ b≤182) ∨ (E=2*b+10 ∧ b≤145) ∨ (E=2*b+11 ∧ b≤108)

/- Parameterized by d as in finite/check_finite.py; no historical branch
    classification enters here. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def finite (a b c : Nat) : Prop :=
  ∃ d, let L := a+b-2
       let E := L+d
       let r := a*b-E
       5≤a ∧ a<18 ∧ a≤b ∧ b≤limit a ∧ d≤3*b-L ∧ E≤3*b ∧ E<d*d ∧
       c=last a b r ∧ L+5≤c ∧ b<c ∧ c<(a-1)*(b-1) ∧ rank a b c=r ∧
       edgeSeven a b E ∧ ¬ middle a b c E

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def short (a b c : Nat) : Prop :=
  let L := a+b-2
  let r := rank a b c
  let E := a*b-r
  let t := c-L
  5≤a ∧ a≤8 ∧ 41≤b ∧ b≤19225 ∧ 5≤t ∧ t+6≤L ∧
    (b≤2000 ∨ (t<610 ∧ 2*(r/a)-b<260)) ∧ middle a b c E ∧ c=last a b r

/- A central point cannot have 3E<ab. This includes the floor correction. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem noCorner (hm : middle a b c E) (eq : E=a*b-rank a b c) : a*b≤3*E := by
  obtain ⟨lo,up,hb,_,ce,_,_⟩ := hm
  let L := a+b-2
  have pos : 0<L+c := by unfold L;omega
  have len : 2≤L := by unfold L;omega
  have top : L+c≤3*(L-2) := by unfold L;omega
  have room : L ≤ a*b+2 := by
    have k := Nat.mul_le_mul_right b lo
    unfold L
    omega
  have ne : a*b*L < (E+1)*(L+c) := by
    have q : rank a b c*(L+c) ≤ a*b*c+(L+c-1) :=
      Nat.div_mul_le_self _ _
    have q2 := Nat.mul_le_mul_right (L+c) (show a*b ≤ E+rank a b c by omega)
    rw [Nat.add_mul, Nat.mul_add (a*b) L c] at q2
    rw [Nat.succ_mul]
    omega
  apply Nat.le_of_not_gt
  intro lt
  have h1 := Nat.mul_le_mul_left (E+1) top
  have h2 := Nat.mul_le_mul_right (L-2) (show (E+1)*3≤a*b+2 by omega)
  rw [Nat.mul_assoc] at h2
  have h3 := congrArg (fun t => a*b*t) (Nat.sub_add_cancel len)
  change a*b*(L-2+2)=a*b*L at h3
  rw [Nat.mul_add,Nat.mul_comm (a*b) 2] at h3
  rw [Nat.add_mul (a*b) 2] at h2
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finiteOf (low : 5≤a) (up : a<18) (ab : a≤b) (bc : b<c) (prod : c<(a-1)*(b-1))
    (edge : a+b-2+5≤c) (bd : b≤limit a) (cap : E≤3*b)
    (he : E=a+b-2+d) (sq : E<d*d) (sum : rank a b c+E=a*b)
    (endpoint : c=last a b (rank a b c))
    (exc : edgeSeven a b E) (away : ¬middle a b c E) : finite a b c := by
  have rr : a*b-(a+b-2+d)=rank a b c := by omega
  refine ⟨d,low,up,ab,bd,by omega,by omega,by omega,?_,edge,bc,prod,rr.symm,?_,?_⟩
  · rw [rr]; exact endpoint
  · rw [←he];exact exc
  rw [←he];exact away

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem shortOf (hm : middle a b c (a*b-rank a b c))
    (endpoint : c=last a b (rank a b c))
    (window : b≤2000 ∨ (b≤19225 ∧ c-(a+b-2)<610 ∧ 2*(rank a b c/a)-b<260)) :
    short a b c := by
  have keep := hm
  obtain ⟨lo,up,hb,edge,ce,_⟩ := keep
  exact ⟨lo,up,hb,by omega,by omega,by omega,by omega,hm,endpoint⟩

end RectangularH3.U2Jan.CertificateScope
end

/- U2Cycle59 -/
section
namespace RectangularH3.U2Jan
variable {a b r:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def next59 (i:Fin a) : Fin a:=⟨if i.val+1<a then i.val+1 else 0,by split <;> omega⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def prev59 (i:Fin a) : Fin a:=⟨if i.val=0 then a-1 else i.val-1,by split <;> omega⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cycle59 (ha:3≤a) (i:Fin a) :
    prev59 (next59 i)=i ∧ next59 (prev59 i)=i ∧
    prev59 i≠i ∧ next59 i≠i ∧ next59 i≠prev59 i:=by
  simp only [←Fin.val_inj,ne_eq,next59,prev59]
  split_ifs <;> first | contradiction | omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def dist59 (a r i:ℕ):ℕ:=(i+1)*r/a-i*r/a
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def count59 (r:ℕ) (i:Fin a):ℕ:=dist59 a r i.val
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def shared59 (b r:ℕ) (i:Fin a):ℕ:=count59 r i+count59 r (next59 i)-b
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def spare59 (b r:ℕ) (i:Fin a):ℕ:=count59 r i-(shared59 b r i+shared59 b r (prev59 i))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem step59 (a r i:ℕ):i*r/a+dist59 a r i=(i+1)*r/a:=by
  have t: i*r/a≤(i+1)*r/a:=Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ i))
  exact Nat.add_sub_of_le t

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem periodic59 (ha:0<a) (r i:ℕ) :
    dist59 a r (i+a)=dist59 a r i:=by
  unfold dist59
  rw [show i+a+1=i+1+a by omega, Nat.add_mul (i+1) a,Nat.add_mul i a,
    Nat.add_mul_div_left _ _ ha,Nat.add_mul_div_left _ _ ha]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem counts59 (ha:0<a) (r:ℕ) :
    (∑i:Fin a,count59 r i)=r:=by
  have s (n:ℕ):(∑i:Fin n,dist59 a r i.val)=n*r/a:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,ih]
      exact step59 a r n
  exact (s a).trans (Nat.mul_div_cancel_left r ha)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pair59 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (i:Fin a) :
    b≤count59 r i + count59 r (next59 i) ∧
    count59 r i + count59 r (next59 i) + count59 r (next59 (next59 i))≤2*b:=by
  have hp:0<a:=by omega
  have n1 (j:Fin a):count59 r (next59 j)=dist59 a r (j.val+1):=by
    unfold count59 next59
    dsimp only
    split
    · rfl
    rename_i h
    rw [show j.val+1=0+a by omega,periodic59 hp]
  have n2:count59 r (next59 (next59 i))=dist59 a r (i.val+2):=by
    rw [n1]
    unfold next59
    dsimp only
    split
    · rfl
    rename_i h
    rw [show i.val+2=(0+1)+a by omega,periodic59 hp]
  rw [n2,n1]
  change b≤dist59 a r i.val+_ ∧ dist59 a r i.val+_+_≤_
  have p:=step59 a r i.val
  have q:=step59 a r (i.val+1)
  have s:=step59 a r (i.val+2)
  have left:=Nat.div_le_div_right (c:=a) (Nat.add_le_add_left lo (i.val*r))
  have right:=Nat.div_le_div_right (c:=a) (Nat.add_le_add_left up (i.val*r))
  rw [Nat.add_mul_div_left _ _ hp,←Nat.add_mul] at left
  rw [Nat.add_mul_div_left _ _ hp,←Nat.add_mul] at right
  rw [show i.val+1+1=i.val+2 by omega] at q
  rw [show i.val+2+1=i.val+3 by omega] at s
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sizes59 (ha:3≤a) (lo:a*b≤2*r) (up:3*r≤a*(2*b)) (i:Fin a) :
    shared59 b r i+shared59 b r (prev59 i)+spare59 b r i=count59 r i ∧
    shared59 b r i+shared59 b r (prev59 i)+spare59 b r i+
      shared59 b r (next59 i)+spare59 b r (next59 i)=b:=by
  have fits (j:Fin a):shared59 b r j+shared59 b r (prev59 j)+spare59 b r j=count59 r j:=by
    have x:=pair59 ha lo up (prev59 j)
    rw [(cycle59 ha j).2.1] at x
    have y:=(pair59 ha lo up j).1
    unfold spare59 shared59
    rw [(cycle59 ha j).2.1]
    omega
  have n:=fits (next59 i)
  rw [(cycle59 ha i).1] at n
  have y:=(pair59 ha lo up i).1
  have d:shared59 b r i+b=count59 r i+count59 r (next59 i):=Nat.sub_add_cancel y
  exact ⟨fits i,by have :=fits i;omega⟩
end RectangularH3.U2Jan
end

/- U2Room -/
section
namespace RectangularH3.U2Jan.Room
open CentralPlan CentralCycle CentralRounding CentralPrimitive
variable {a b c t r s m D F : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def width (b t : ℕ) := (7*(2*b+t+4)+32)/8
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def floor (m D b t : ℕ) := (m*D-width b t-1)/(2*D+2)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Conditions (a b c t r m D F : ℕ) : Prop where
  lo : 5≤a
  up : a≤8
  hb : 41≤b
  cc : c+2=a+b+t
  size : m=r/a
  dd : b+D=2*m
  dt : 2*D≤t
  pos : 1≤D
  share : width b t+F*(2*D+2)<m*D
  wide : 3*(D+2)≤F
  tall : 2*(m+1)+(D+2)+5≤c
  short : c≤2*m+F
  low : a+2*(D+2)+m+1≤b
  space : F+a+2*(D+2)≤(F-3*(D+2))*(c-2*(m+1))

/- A test on the three dimensions alone. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def check (a b c : ℕ) :=
  let r := CertificateScope.rank a b c
  let t := c-(a+b-2)
  let m := r/a
  let D := 2*m-b
  let F := floor m D b t
  decide (5≤a ∧ a≤8 ∧ 41≤b ∧ c+2=a+b+t ∧ 2*D≤t ∧ 1≤D ∧ 3*(D+2)≤F ∧
    2*(m+1)+(D+2)+5≤c ∧ c≤2*m+F ∧ a+2*(D+2)+m+1≤b ∧
    F+a+2*(D+2)≤(F-3*(D+2))*(c-2*(m+1)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem conditions (ok : check a b c=true) :
    let r := CertificateScope.rank a b c
    let t := c-(a+b-2)
    let m := r/a
    let D := 2*m-b
    let F := floor m D b t
    Conditions a b c t r m D F := by
  unfold check at ok
  dsimp only at ok ⊢
  rw [decide_eq_true_eq] at ok
  obtain ⟨ha,hu,hb,hc,dt,pos,wide,tall,short,low,space⟩ := ok
  refine ⟨ha,hu,hb,hc,rfl,by omega,dt,pos,?_,wide,tall,short,low,space⟩
  let m := CertificateScope.rank a b c/a
  let D := 2*m-b
  let w := width b (c-(a+b-2))
  let f := floor m D b (c-(a+b-2))
  have ge : 0<f := by change 3*(D+2)≤f at wide;omega
  have le : f*(2*D+2) ≤ m*D-w-1 := Nat.div_mul_le_self _ _
  have u : 0<f*(2*D+2) := Nat.mul_pos ge (by omega)
  change w+f*(2*D+2)<m*D
  omega

/- The balance recurrence needs no b ≥ 2001 cut. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem balanced (h : Conditions a b c t r m D F) (ss : s+a*b*c+2*r=r*(a+b+c)) (i : Nat) :
    let T := tab a b c t r s m D
    T.N i+T.M i*T.d i+T.C (T.prev i)=T.K i*T.l i+T.sigma i+T.C i := by
  have lo := h.lo
  have hb := h.hb
  have len := h.tall
  have low := h.low
  have dt := h.dt
  have cc := h.cc
  have dd := h.dd
  have hp : 0<a := by omega
  have bits (k : Nat) : M a r k = m+bit a r m k ∧ bit a r m k ≤ 1 := by
    have z := range hp r k
    rw [←h.size] at z
    unfold bit
    omega
  obtain ⟨eu,hu⟩ := bits i
  obtain ⟨ev,hv⟩ := bits (i+1)
  obtain ⟨ew,hw⟩ := bits (i+2)
  have n := (others h.lo h.size (i+1)).1
  rw [show i+1+1=i+2 from rfl] at n
  have e1 := step a r i
  have e2 := step a r (i+1)
  have e3 := step a r (i+2)
  rw [eu] at e1
  rw [ev] at e2
  rw [ew] at e3
  dsimp only [tab]
  rw [preC hp,eu]
  apply recurrence lo dd cc ss rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold nextD;omega) e1 e2 e3 (step a s (i+2)) hu hv hw
    (rem_lt hp _ _) (rem_lt hp _ _) (rem_lt hp _ _) (rem_lt hp _ _)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem actual (h : Conditions a b c t r m D F)
    (ss : s+a*b*c+2*r=r*(a+b+c)) :
    let T := tab a b c t r s m D
    Shape T a m D ∧ ∀ i, T.C i ≤ width b t := by
  have lo := h.lo
  have up := h.up
  have hb := h.hb
  have dd := h.dd
  have dt := h.dt
  have hp : 0<a := by omega
  refine ⟨⟨⟨lo,up⟩,?_,fun _ hi => back_lt hp hi,fun i _ => balanced h ss i⟩,?_⟩
  · intro i _
    dsimp only [tab,nextD]
    have u := CentralRounding.range hp r i
    have v := CentralRounding.range hp r (i+1)
    rw [←h.size] at u v
    omega
  intro i
  dsimp only [tab,valC,width]
  have w : 8*valC a b t r s m D i ≤ 7*(2*b+t+4)+32 := by
    unfold valC
    apply reserve_width lo up (by omega) (rem_lt hp _ _)
  unfold valC at w
  dsimp only at w
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem slack (ha : 5≤a) (rk : r=CertificateScope.rank a b c) :
    (r*(a+b-2+c)-a*b*c)+a*b*c+2*r=r*(a+b+c) := by
  let z := a+b-2+c
  have hz : 0<z := by unfold z;omega
  have div := Nat.div_add_mod (a*b*c+(z-1)) z
  have mod := Nat.mod_lt (a*b*c+(z-1)) hz
  change r=(a*b*c+(z-1))/z at rk
  rw [←rk,Nat.mul_comm z] at div
  rw [show a+b+c=z+2 by unfold z;omega,Nat.mul_add r z,Nat.mul_comm r 2]
  change (r*z-a*b*c)+a*b*c+2*r=r*z+2*r
  omega
end RectangularH3.U2Jan.Room
end

/- U2RoomSides -/
section
namespace RectangularH3.U2Jan.Room
open CentralPlan CentralCycle CentralRounding
variable {a b c t r s m D F i : ℕ} {T : Table}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def base (D F : ℕ) := F*(D+2)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def left (T : Table) (D F i : ℕ) := T.M i-q T (base D F) i-1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def right (T : Table) (D F i : ℕ) := q T (base D F) i
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def last (T : Table) (D F i : ℕ) := CentralPlan.r T (base D F) i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sides (h : Conditions a b c t r m D F) (hs : Shape T a m D)
    (hw : ∀ i, T.C i≤width b t) (hi : i<a) :
    F≤left T D F i ∧ F≤right T D F i ∧
    left T D F i+right T D F i+1=T.M i ∧ last T D F i≤T.d i := by
  obtain ⟨mi,_,di,ds⟩ := hs.source i hi
  have pos : 0<T.d i := lt_of_lt_of_le h.pos di
  have qlo : F≤q T (base D F) i := by
    rw [q,Nat.le_div_iff_mul_le pos]
    exact (Nat.mul_le_mul_left F ds).trans (Nat.le_add_left _ _)
  have qhi : q T (base D F) i<m-F := by
    rw [q,Nat.div_lt_iff_lt_mul pos]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (m-F) di)
    have z := h.share
    have w := hw i
    rw [show 2*D+2=D+2+D by omega,Nat.mul_add] at z
    rw [Nat.sub_mul]
    unfold base
    omega
  unfold left right last CentralPlan.r
  have rem := Nat.mod_lt (T.C i+base D F) pos
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem payment (h : Conditions a b c t r m D F) (hs : Shape T a m D)
    (hw : ∀ i, T.C i≤width b t) (hi : i<a) :
    T.K i*T.l i+last T D F i≤T.N i+left T D F i*T.d i+T.d i+
      right T D F (T.prev i)*T.d (T.prev i)+last T D F (T.prev i) := by
  have bal := hs.balance i hi
  rw [←(sides h hs hw hi).2.2.1,Nat.succ_mul,Nat.add_mul] at bal
  have cost (k : ℕ) : right T D F k*T.d k+last T D F k=T.C k+base D F := by
    rw [right,last,q,CentralPlan.r,Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have c1 := cost i
  have c2 := cost (T.prev i)
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nextM (ha : 0<a) (r : ℕ) (i : Fin a) :
    count59 r (next59 i)=M a r (i.val+1) := by
  by_cases hi : i.val+1<a
  · simp only [count59,next59,if_pos hi];rfl
  have e : i.val+1=a := by omega
  have u := (cycle ha r 0).1
  rw [Nat.zero_add] at u
  rw [e,u];simp only [count59,next59,if_neg hi];rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem twice (ha : 0<a) (r : ℕ) (i : Fin a) :
    count59 r (next59 (next59 i))=M a r (i.val+2) := by
  rw [nextM ha]
  by_cases hi : i.val+1<a
  · simp only [next59,if_pos hi]
  have e : i.val+2=1+a := by omega
  rw [e,(cycle ha r 1).1];simp only [next59,if_neg hi]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem specification (h : Conditions a b c t r m D F)
    (ss : s+a*b*c+2*r=r*(a+b+c)) (i : Fin a) :
    let T := tab a b c t r s m D
    F≤left T D F i.val ∧ F≤right T D F i.val ∧
    left T D F i.val+right T D F i.val+1=count59 r i ∧ last T D F i.val≤shared59 b r i ∧
    b+shared59 b r i=count59 r i+count59 r (next59 i) ∧ shared59 b r i≤D+2 := by
  have hp : 0<a := lt_of_lt_of_le (by decide) h.lo
  obtain ⟨hs,hw⟩ := actual h ss
  obtain ⟨p,q,m0,v⟩ := sides h hs hw i.isLt
  let T := tab a b c t r s m D
  have di : shared59 b r i=T.d i.val := by rw [shared59,nextM hp];rfl
  have d := (hs.source i.val i.isLt).2.2
  rw [←di] at d
  have pos := h.pos
  refine ⟨p,q,m0,by rw [di];exact v,?_,d.2⟩
  unfold shared59 at *
  omega
end RectangularH3.U2Jan.Room
end

/- DuetU2.Degeneration -/
section
/-!
# 退化・極限の議論を多項式と非零小行列式で置き換える枠組み

第24版第8章（第8.37〜8.43節、補題8.5、補題8.7、補遺〜補遺九）では
「ε, η → 0 の極限でこの次元なら、非零小行列式で η、次に ε を非零に戻せる」
という議論を繰り返し使う。ここでは極限を一切使わず、次の代数的事実で置き換える。

* 行と列を変数 `X` の冪で割った行列 `N` の `X = 0` での行列式が非零なら、
  元の行列 `M` の行列式は非零多項式である（`det_ne_zero_of_limit`）。
* 非零多項式は、任意の有限集合を避けた点で値が非零（`exists_eval_ne_zero_avoid`）。
  有限個の条件を同時に満たす点もとれる（`exists_common_nonroot`）。
* 二段の極限（まず η、次に ε）は係数環を `K[X]` とした同じ補題を二回使えばよい
  （`det_ne_zero_of_two_step_limit`, `exists_two_step_point`）。
* 正方小行列式が非零なら階数はその大きさ以上（`le_rank_of_det_submatrix_ne_zero`）。

いずれも Mathlib のみに依存し、sorry・追加公理・native_decide を使わない。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

section Field

variable {K : Type*} [Field K] [Infinite K]

/- 非零多項式は任意の有限集合 `S` の外の点で非零値をとる。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_eval_ne_zero_avoid (p : K[X]) (hp : p ≠ 0) (S : Finset K) :
    ∃ x, x ∉ S ∧ p.eval x ≠ 0 := by
  by_contra! h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono (fun x hx => ?_) (Set.Finite.infinite_compl S.finite_toSet)
  exact h x hx

/- 有限個の非零多項式は、有限集合 `S` の外の共通の点で全て非零値をとる
（論文の「一位置ごとの非消滅条件を掛ければ全位置で成立する」）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_common_nonroot {ι : Type*} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, p i ≠ 0) (S : Finset K) :
    ∃ x, x ∉ S ∧ ∀ i ∈ s, (p i).eval x ≠ 0 := by
  have hq : (∏ i ∈ s, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨x, hxS, hx⟩ := exists_eval_ne_zero_avoid _ hq S
  refine ⟨x, hxS, fun i hi => ?_⟩
  rw [Polynomial.eval_prod] at hx
  exact (Finset.prod_ne_zero_iff.mp hx) i hi

/- 零でない点で非零値をとる版（`ε ≠ 0` に戻す操作）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_ne_zero_eval_ne_zero (p : K[X]) (hp : p ≠ 0) (S : Finset K) :
    ∃ x, x ∉ S ∧ x ≠ 0 ∧ p.eval x ≠ 0 := by
  classical
  obtain ⟨x, hx, hpx⟩ := exists_eval_ne_zero_avoid p hp (insert 0 S)
  refine ⟨x, fun h => hx (Finset.mem_insert_of_mem h), fun h => hx ?_, hpx⟩
  rw [h]; exact Finset.mem_insert_self 0 S

end Field

section Domain

variable {A : Type*} [CommRing A] [IsDomain A]

/- 最低次の項：`p = X^k * q` で `q(0) ≠ 0` なら `p ≠ 0`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ne_zero_of_eq_X_pow_mul {p q : A[X]} {k : ℕ} (h : p = X ^ k * q)
    (hq : q.eval 0 ≠ 0) : p ≠ 0 := by
  rw [h]
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun hq0 => hq ?_)
  rw [hq0, eval_zero]

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [IsDomain A] in
/- 行を `X^(α i)`、列を `X^(β j)` で割った行列 `N` を考える。
`M i j = X^(α i + β j) * N i j` なら `det M = X^(Σα + Σβ) * det N`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem det_eq_of_scaled (M N : Matrix n n A[X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j) :
    M.det = X ^ (∑ i, α i + ∑ j, β j) * N.det := by
  have hM : M = diagonal (fun i => (X : A[X]) ^ α i) * N * diagonal (fun j => X ^ β j) := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal, diagonal_mul, hMN, pow_add]
    ring
  rw [hM, det_mul, det_mul, det_diagonal, det_diagonal,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
  ring

/- **極限を使わない退化補題。** 行と列を `X` の冪で割った行列の `X = 0` での値
（論文の「極限の行列」）の行列式が非零なら、元の行列の行列式は非零多項式である。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem det_ne_zero_of_limit (M N : Matrix n n A[X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (h0 : (N.map (eval 0)).det ≠ 0) : M.det ≠ 0 := by
  refine ne_zero_of_eq_X_pow_mul (det_eq_of_scaled M N α β hMN) ?_
  have := (Polynomial.evalRingHom (0 : A)).map_det N
  rw [coe_evalRingHom] at this
  rw [this]
  exact h0

/- 二段の退化（まず外側の変数 `η`、次に内側の変数 `ε`）。
`M` の成分は `(K[ε])[η]`。外側で割った `N` の `η = 0` での値 `N₀`（成分は `K[ε]`）を、
さらに内側で割った `N₁` の `ε = 0` での行列式が非零なら、`det M ≠ 0`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem det_ne_zero_of_two_step_limit (M N : Matrix n n A[X][X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (N₁ : Matrix n n A[X]) (γ δ : n → ℕ)
    (hN : ∀ i j, (N i j).eval 0 = X ^ (γ i + δ j) * N₁ i j)
    (h0 : (N₁.map (eval 0)).det ≠ 0) : M.det ≠ 0 := by
  refine det_ne_zero_of_limit M N α β hMN ?_
  exact det_ne_zero_of_limit (N.map (eval 0)) N₁ γ δ (fun i j => by simpa using hN i j) h0

end Domain

section Points

variable {K : Type*} [Field K] [Infinite K]

/- 二変数の非零多項式は、内側 `ε`・外側 `η` ともに有限集合を避け、かつ零でない点で
非零値をとる。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_two_step_point (P : K[X][X]) (hP : P ≠ 0) (S : Finset K) :
    ∃ ε η, ε ∉ S ∧ ε ≠ 0 ∧ η ∉ S ∧ η ≠ 0 ∧
      ((P.map (Polynomial.evalRingHom ε)).eval η) ≠ 0 := by
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  obtain ⟨ε, hεS, hε0, hεl⟩ := exists_ne_zero_eval_ne_zero _ hl S
  have hmap : P.map (Polynomial.evalRingHom ε) ≠ 0 := by
    intro h
    apply hεl
    have := congrArg (fun q => q.coeff P.natDegree) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, coe_evalRingHom] at this
    exact this
  obtain ⟨η, hηS, hη0, hη⟩ := exists_ne_zero_eval_ne_zero _ hmap S
  exact ⟨ε, η, hεS, hε0, hηS, hη0, hη⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/- 一段の退化から、零でない具体的な `ε` で行列式が非零になる点を得る。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_det_ne_zero_of_limit (M N : Matrix n n K[X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (h0 : (N.map (eval 0)).det ≠ 0) (S : Finset K) :
    ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ (M.map (eval ε)).det ≠ 0 := by
  obtain ⟨ε, h1, h2, h3⟩ :=
    exists_ne_zero_eval_ne_zero _ (det_ne_zero_of_limit M N α β hMN h0) S
  refine ⟨ε, h1, h2, ?_⟩
  have := (Polynomial.evalRingHom ε).map_det M
  rw [coe_evalRingHom] at this
  rw [this] at h3
  exact h3

/- 二段の退化から、零でない具体的な `ε, η` で行列式が非零になる点を得る
（論文の「非零小行列式で η、次に ε を非零に戻せる」）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_det_ne_zero_of_two_step_limit (M N : Matrix n n K[X][X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (N₁ : Matrix n n K[X]) (γ δ : n → ℕ)
    (hN : ∀ i j, (N i j).eval 0 = X ^ (γ i + δ j) * N₁ i j)
    (h0 : (N₁.map (eval 0)).det ≠ 0) (S : Finset K) :
    ∃ ε η, ε ∉ S ∧ ε ≠ 0 ∧ η ∉ S ∧ η ≠ 0 ∧
      (M.map (fun p => (p.map (Polynomial.evalRingHom ε)).eval η)).det ≠ 0 := by
  obtain ⟨ε, η, h1, h2, h3, h4, h5⟩ :=
    exists_two_step_point _ (det_ne_zero_of_two_step_limit M N α β hMN N₁ γ δ hN h0) S
  refine ⟨ε, η, h1, h2, h3, h4, ?_⟩
  let f : K[X][X] →+* K := (Polynomial.evalRingHom η).comp
    (Polynomial.mapRingHom (Polynomial.evalRingHom ε))
  have hf := f.map_det M
  have : M.map (fun p => (p.map (Polynomial.evalRingHom ε)).eval η) = f.mapMatrix M := by
    refine Matrix.ext fun i j => ?_; rfl
  rw [this, ← hf]
  exact h5

end Points

section Rank

variable {K : Type*} [Field K]

/- 正方小行列式が非零なら、階数はその大きさ以上。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem le_rank_of_det_submatrix_ne_zero {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix m n K) (r : k → m) (c : k → n)
    (h : (A.submatrix r c).det ≠ 0) : Fintype.card k ≤ A.rank := by
  have hu : IsUnit (A.submatrix r c) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  rw [← Matrix.rank_of_isUnit _ hu]
  exact Matrix.rank_submatrix_le A r c

variable [Infinite K]

/- **一般階数の下界。** 多項式成分の行列 `M` の正方小行列（行 `r`、列 `c`）について、
冪で割った極限の行列式が非零なら、有限集合を避けた零でない `ε` で階数は `card k` 以上。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_rank_ge_of_limit {m n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (M : Matrix m n K[X]) (r : k → m) (c : k → n) (N : Matrix k k K[X]) (α β : k → ℕ)
    (hMN : ∀ i j, M (r i) (c j) = X ^ (α i + β j) * N i j)
    (h0 : (N.map (eval 0)).det ≠ 0) (S : Finset K) :
    ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ Fintype.card k ≤ (M.map (eval ε)).rank := by
  obtain ⟨ε, h1, h2, h3⟩ :=
    exists_det_ne_zero_of_limit (M.submatrix r c) N α β (fun i j => hMN i j) h0 S
  exact ⟨ε, h1, h2, le_rank_of_det_submatrix_ne_zero _ r c h3⟩

/- 有限個の位置（添字 `ι`）ごとに非零小行列式の条件があれば、全ての位置で同時に
階数の下界を満たす零でない `ε` が存在する。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_rank_ge_simultaneous {ι : Type*} (s : Finset ι)
    {m n : ι → Type*} [∀ i, Fintype (n i)] {k : ι → Type*} [∀ i, Fintype (k i)]
    [∀ i, DecidableEq (k i)]
    (M : ∀ i, Matrix (m i) (n i) K[X]) (r : ∀ i, k i → m i) (c : ∀ i, k i → n i)
    (hdet : ∀ i ∈ s, ((M i).submatrix (r i) (c i)).det ≠ 0) (S : Finset K) :
    ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧ ∀ i ∈ s, Fintype.card (k i) ≤ ((M i).map (eval ε)).rank := by
  classical
  obtain ⟨ε, h1, h2⟩ := exists_common_nonroot s (fun i => ((M i).submatrix (r i) (c i)).det)
    hdet (insert 0 S)
  refine ⟨ε, fun h => h1 (Finset.mem_insert_of_mem h),
    fun h => h1 (by rw [h]; exact Finset.mem_insert_self 0 S), fun i hi => ?_⟩
  refine le_rank_of_det_submatrix_ne_zero _ (r i) (c i) ?_
  have := (Polynomial.evalRingHom ε).map_det ((M i).submatrix (r i) (c i))
  rw [coe_evalRingHom] at this
  have h := h2 i hi
  rw [this] at h
  exact h

end Rank

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
instance : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective

/- 複素数での具体形（`GridBase.lean` の `grid_of_complex` に渡す前段）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complex_exists_det_ne_zero_of_two_step_limit {n : Type*} [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℂ[X][X]) (α β : n → ℕ)
    (hMN : ∀ i j, M i j = X ^ (α i + β j) * N i j)
    (N₁ : Matrix n n ℂ[X]) (γ δ : n → ℕ)
    (hN : ∀ i j, (N i j).eval 0 = X ^ (γ i + δ j) * N₁ i j)
    (h0 : (N₁.map (eval 0)).det ≠ 0) (S : Finset ℂ) :
    ∃ ε η : ℂ, ε ∉ S ∧ ε ≠ 0 ∧ η ∉ S ∧ η ≠ 0 ∧
      (M.map (fun p => (p.map (Polynomial.evalRingHom ε)).eval η)).det ≠ 0 :=
  exists_det_ne_zero_of_two_step_limit M N α β hMN N₁ γ δ hN h0 S

end RectangularH3.DuetU2
end

/- DuetU2.Generic -/
section
/-!
# 「一般の階数」の代数的な扱い

論文の「一般の階数が k 以上」を、多変数多項式成分の行列の k 次小行列式が非零多項式である
こととして扱う（`GenericRankGE`）。

* 階数 k 以上なら非零の k 次小行列式がある（`exists_minor_of_le_rank`）。
* 一点で階数 k 以上なら一般の階数は k 以上（`genericRankGE_of_point`）。
  論文が証明の中で特別な値（例：補題8.5 の `v_j = s_j`）を選ぶ操作はこれで正当化される。
* 有限個の一般条件は、共通の一点で同時に成り立つ（`exists_point_of_genericRankGE`）。
  論文の「各条件の非消滅を掛ければ全てで成立する」に当たる。
-/

namespace RectangularH3.DuetU2

open Matrix Module

variable {K : Type*} [Field K]

/- 階数が `k` 以上なら、一次独立な `k` 本の列を選べる。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_cols_of_le_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    {k : ℕ} (hk : k ≤ A.rank) : ∃ c : Fin k → n, LinearIndependent K (fun i => A.col (c i)) := by
  rw [rank_eq_finrank_span_cols] at hk
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  choose c hc using hf
  refine ⟨fun i => c (Fin.castLE hk i), ?_⟩
  have : (fun i : Fin k => A.col (c (Fin.castLE hk i))) = f ∘ Fin.castLE hk := by
    funext i; exact hc _
  rw [this]
  exact hli.comp _ (Fin.castLE_injective hk)

/- 階数が `k` 以上なら、非零の `k` 次正方小行列式がある。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_minor_of_le_rank {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    {k : ℕ} (hk : k ≤ A.rank) : ∃ r : Fin k → m, ∃ c : Fin k → n, (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_cols_of_le_rank A hk
  set B := A.submatrix id c with hBdef
  have hB : B.rank = k := by
    rw [rank_eq_finrank_span_cols]
    have : B.col = fun i => A.col (c i) := by funext i j; rfl
    rw [this, finrank_span_eq_card hc, Fintype.card_fin]
  have hBt : k ≤ Bᵀ.rank := by rw [rank_transpose, hB]
  obtain ⟨r, hr⟩ := exists_cols_of_le_rank Bᵀ hBt
  refine ⟨r, c, ?_⟩
  have hD : IsUnit (Bᵀ.submatrix id r) := by
    rw [← linearIndependent_cols_iff_isUnit]
    have : (Bᵀ.submatrix id r).col = fun j => Bᵀ.col (r j) := by funext j i; rfl
    rw [this]; exact hr
  have : Bᵀ.submatrix id r = (A.submatrix r c)ᵀ := by
    refine Matrix.ext fun i j => ?_; rfl
  rw [this, isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero] at hD
  exact hD

/- 階数の下界と非零小行列式は同値。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem le_rank_iff_exists_minor {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n K)
    (k : ℕ) : k ≤ A.rank ↔ ∃ r : Fin k → m, ∃ c : Fin k → n, (A.submatrix r c).det ≠ 0 := by
  refine ⟨exists_minor_of_le_rank A, fun ⟨r, c, h⟩ => ?_⟩
  simpa using le_rank_of_det_submatrix_ne_zero A r c h

variable {σ : Type*}

/- 一般の階数が `k` 以上：`k` 次小行列式で非零多項式になるものがある。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def GenericRankGE {m n : Type*} (M : Matrix m n (MvPolynomial σ K)) (k : ℕ) : Prop :=
  ∃ r : Fin k → m, ∃ c : Fin k → n, (M.submatrix r c).det ≠ 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem det_map_eval {k : Type*} [Fintype k] [DecidableEq k]
    (N : Matrix k k (MvPolynomial σ K)) (x : σ → K) :
    (N.map (MvPolynomial.eval x)).det = MvPolynomial.eval x N.det := by
  rw [(MvPolynomial.eval x).map_det N]; rfl

/- 一点で階数 `k` 以上なら一般の階数は `k` 以上。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem genericRankGE_of_point {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n (MvPolynomial σ K)) (x : σ → K) {k : ℕ}
    (h : k ≤ (M.map (MvPolynomial.eval x)).rank) : GenericRankGE M k := by
  obtain ⟨r, c, hrc⟩ := exists_minor_of_le_rank _ h
  refine ⟨r, c, fun h0 => hrc ?_⟩
  have : (M.map (MvPolynomial.eval x)).submatrix r c = (M.submatrix r c).map (MvPolynomial.eval x) := rfl
  rw [this, det_map_eval, h0, map_zero]

/- 有限個の一般階数条件は共通の一点で同時に成立する。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_point_of_genericRankGE [Infinite K] {ι : Type*} (s : Finset ι)
    {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (M : ∀ i, Matrix (m i) (n i) (MvPolynomial σ K)) (k : ι → ℕ)
    (h : ∀ i ∈ s, GenericRankGE (M i) (k i)) :
    ∃ x : σ → K, ∀ i ∈ s, k i ≤ ((M i).map (MvPolynomial.eval x)).rank := by
  classical
  choose r c hrc using fun i : s => h i i.2
  set Q := ∏ i : s, ((M i).submatrix (r i) (c i)).det with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hrc i)
  obtain ⟨x, hx⟩ : ∃ x : σ → K, MvPolynomial.eval x Q ≠ 0 := by
    by_contra! hall
    exact hQ0 (MvPolynomial.funext (fun x => by rw [hall x, map_zero]))
  refine ⟨x, fun i hi => ?_⟩
  rw [hQ, map_prod] at hx
  have hi' := (Finset.prod_ne_zero_iff.mp hx) ⟨i, hi⟩ (Finset.mem_univ _)
  have : ((M i).map (MvPolynomial.eval x)).submatrix (r ⟨i, hi⟩) (c ⟨i, hi⟩) =
      ((M i).submatrix (r ⟨i, hi⟩) (c ⟨i, hi⟩)).map (MvPolynomial.eval x) := rfl
  have h2 := le_rank_of_det_submatrix_ne_zero ((M i).map (MvPolynomial.eval x))
    (r ⟨i, hi⟩) (c ⟨i, hi⟩) (by rw [this, det_map_eval]; exact hi')
  simpa using h2

end RectangularH3.DuetU2
end

/- DuetU2.SpanLimit -/
section
/-!
# 張る空間の次元：極限と消滅形式

第8.28節の結びは二つの一般原理による。

* `exists_finrank_span_ge_of_limit`：多項式で径数付けたベクトルの族で、各ベクトルが
  `η^{e_k}` 倍の形なら、倍率を除いた族の `η = 0` での張る次元は、有限個を除く全ての `η` で
  元の族の張る次元以下（非零小行列式で極限前に戻す）。
* `le_finrank_span_of_annihilator`：`C` の外で零となる形式が族を全て消すなら零、という
  ときは、張る空間の次元は `|C|` 以上（第8.27節末の次元の数え方）。
-/

namespace RectangularH3.DuetU2

open Polynomial Module Submodule Matrix

variable {F : Type*} [Field F]

/- **極限からの次元の下界。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_finrank_span_ge_of_limit [Infinite F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V V' : κ → ι → F[X]) (e : κ → ℕ) (hV : ∀ k i, V k i = X ^ e k * V' k i) (S : Finset F) :
    ∃ ε, ε ∉ S ∧ ε ≠ 0 ∧
      finrank F (span F (Set.range fun k => fun i => (V' k i).eval 0)) ≤
        finrank F (span F (Set.range fun k => fun i => (V k i).eval ε)) := by
  classical
  set A0 : Matrix ι κ F := Matrix.of fun i k => (V' k i).eval 0 with hA0
  set r := finrank F (span F (Set.range fun k => fun i => (V' k i).eval 0))
  have hcols0 : (Set.range A0.col) = Set.range fun k => fun i => (V' k i).eval 0 := by
    congr 1
  have hr : r ≤ A0.rank := by
    rw [rank_eq_finrank_span_cols, hcols0]
  obtain ⟨rr, cc, hdet⟩ := exists_minor_of_le_rank A0 hr
  set M : Matrix ι κ F[X] := Matrix.of fun i k => V k i
  obtain ⟨ε, h1, h2, h3⟩ := exists_rank_ge_of_limit M rr cc
    (Matrix.of fun i j => V' (cc j) (rr i)) (fun _ => 0) (fun j => e (cc j))
    (fun i j => by simp [M, hV]) (by
      convert hdet using 2
      ext i j; simp [hA0]) S
  refine ⟨ε, h1, h2, ?_⟩
  have : (M.map (eval ε)).rank =
      finrank F (span F (Set.range fun k => fun i => (V k i).eval ε)) := by
    rw [rank_eq_finrank_span_cols]
    congr 2
  simpa [this] using h3

/- **消滅形式による次元の下界。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem le_finrank_span_of_annihilator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Set (ι → F)) (C : Finset ι)
    (h : ∀ x : ι → F, (∀ i ∉ C, x i = 0) → (∀ s ∈ S, x ⬝ᵥ s = 0) → x = 0) :
    C.card ≤ finrank F (span F S) := by
  classical
  let E : (C → F) →ₗ[F] (ι → F) :=
    LinearMap.pi fun i => if hi : i ∈ C then LinearMap.proj (⟨i, hi⟩ : C) else 0
  let B : (ι → F) →ₗ[F] Module.Dual F (ι → F) :=
    LinearMap.mk₂ F (fun x y => x ⬝ᵥ y) add_dotProduct smul_dotProduct dotProduct_add
      dotProduct_smul
  let φ := (span F S).subtype.dualMap ∘ₗ B ∘ₗ E
  have hE : ∀ y i, E y i = if hi : i ∈ C then y ⟨i, hi⟩ else 0 := by
    intro y i; simp only [E, LinearMap.pi_apply]; split_ifs <;> rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hx : E y = 0 := by
      refine h (E y) (fun i hi => by rw [hE, dif_neg hi]) (fun s hs => ?_)
      have := LinearMap.congr_fun hy ⟨s, subset_span hs⟩
      simpa [φ, B] using this
    funext i
    have := congrFun hx i
    rw [hE, dif_pos i.2] at this
    simpa using this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  exact this

end RectangularH3.DuetU2
end

/- DuetU2.TangentLimit -/
section
/-!
# 接空間の極限原理（第7.77節 補題7.33 の枠組み）

`ComplexSpanD a b c r` は U2 の公式の目標 `ComplexSpan a b c r`（`Target.lean`）と字句どおり同じ定義で、
`r` 点での接空間の和が全テンソル空間であること。

`complexSpan_of_limit`：点の座標が `ε` の多項式で、接ベクトルの多項式係数の結合 `V_k(ε)` が
`V_k = ε^{e_k} V'_k` と割れて `V'_k(0)` が全空間を張るなら、`ComplexSpanD a b c r`。
論文の δ、θ、η の極限は、指数を一つの `ε` の冪に並べてこの形に書く。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

/- U2 の `ComplexSpan` と同じ定義。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ComplexSpanD (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

variable {a b c r : ℕ}

/- 接写像 `(u, v, w) ↦ Σ_t (u_t⊗y_t⊗z_t + x_t⊗v_t⊗z_t + x_t⊗y_t⊗w_t)`（平坦化した座標）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def tanMap (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) :
    ((Fin r → Fin a → ℂ) × (Fin r → Fin b → ℂ) × (Fin r → Fin c → ℂ)) →ₗ[ℂ]
      (Fin a × Fin b × Fin c → ℂ) where
  toFun uvw := fun ijk => ∑ t, (uvw.1 t ijk.1 * (y t ijk.2.1 * z t ijk.2.2) +
    x t ijk.1 * (uvw.2.1 t ijk.2.1 * z t ijk.2.2) + x t ijk.1 * (y t ijk.2.1 * uvw.2.2 t ijk.2.2))
  map_add' p q := by
    funext ijk; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  map_smul' s p := by
    funext ijk; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complexSpan_of_range (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : LinearMap.range (tanMap x y z) = ⊤) : ComplexSpanD a b c r := by
  refine ⟨x, y, z, fun T => ?_⟩
  obtain ⟨uvw, huvw⟩ := (LinearMap.range_eq_top.mp h) (fun ijk => T ijk.1 ijk.2.1 ijk.2.2)
  refine ⟨uvw.1, uvw.2.1, uvw.2.2, fun i j k => ?_⟩
  have := congrFun huvw (i, j, k)
  simp only [tanMap, LinearMap.coe_mk, AddHom.coe_mk] at this
  exact this.symm

/- **極限原理。** 多項式の点 `X, Y, Z` と、接ベクトルの多項式結合 `V k = Σ_t (U⊗Y⊗Z + X⊗Vv⊗Z + X⊗Y⊗W)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complexSpan_of_limit {κ : Type*} [Fintype κ]
    (X : Fin r → Fin a → ℂ[X]) (Y : Fin r → Fin b → ℂ[X]) (Z : Fin r → Fin c → ℂ[X])
    (U : κ → Fin r → Fin a → ℂ[X]) (Vv : κ → Fin r → Fin b → ℂ[X]) (W : κ → Fin r → Fin c → ℂ[X])
    (V' : κ → Fin a × Fin b × Fin c → ℂ[X]) (e : κ → ℕ)
    (hV : ∀ k ijk, ∑ t, (U k t ijk.1 * (Y t ijk.2.1 * Z t ijk.2.2) +
      X t ijk.1 * (Vv k t ijk.2.1 * Z t ijk.2.2) + X t ijk.1 * (Y t ijk.2.1 * W k t ijk.2.2)) =
        Polynomial.X ^ e k * V' k ijk)
    (hspan : span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0) = ⊤) :
    ComplexSpanD a b c r := by
  classical
  set V : κ → Fin a × Fin b × Fin c → ℂ[X] := fun k ijk => ∑ t, (U k t ijk.1 * (Y t ijk.2.1 * Z t ijk.2.2) +
      X t ijk.1 * (Vv k t ijk.2.1 * Z t ijk.2.2) + X t ijk.1 * (Y t ijk.2.1 * W k t ijk.2.2)) with hVdef
  obtain ⟨ε, -, -, hε⟩ := exists_finrank_span_ge_of_limit V V' e (fun k ijk => hV k ijk) ∅
  set x : Fin r → Fin a → ℂ := fun t i => (X t i).eval ε
  set y : Fin r → Fin b → ℂ := fun t j => (Y t j).eval ε
  set z : Fin r → Fin c → ℂ := fun t k => (Z t k).eval ε
  apply complexSpan_of_range x y z
  have hsub : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval ε) ≤ LinearMap.range (tanMap x y z) := by
    rw [span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨(fun t i => (U k t i).eval ε, fun t j => (Vv k t j).eval ε, fun t l => (W k t l).eval ε), ?_⟩
    funext ijk
    simp only [tanMap, LinearMap.coe_mk, AddHom.coe_mk, hVdef, eval_finsetSum, eval_add, eval_mul, x, y, z]
  have hfull : finrank ℂ (Fin a × Fin b × Fin c → ℂ) ≤
      finrank ℂ (LinearMap.range (tanMap x y z)) := by
    have h1 : finrank ℂ (span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0)) =
        finrank ℂ (Fin a × Fin b × Fin c → ℂ) := by rw [hspan, finrank_top]
    rw [← h1]
    exact hε.trans (Submodule.finrank_mono hsub)
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hfull)

end RectangularH3.DuetU2
end

/- DuetU2.Lemma733 -/
section
/-!
# 第7.77節 補題7.33 の極限形

点 `t ∈ ι` に番号 `blk t`（第一辺の基底番号）と、その番号の「次」`nxt (blk t)` を与え、
`x_t = e_{blk t} + δ (s_t e_{nxt} + θ V_t)`、`δ = ε^N`、`θ = ε`（`N ≥ 2`、まず `δ`、次に `θ` を零へ）とする。
次の五種の列を使う（いずれも実際の接ベクトルの多項式結合）。
* `S1`：`x_t ⊗ y_t ⊗ γ`、極限 `e_{blk t} ⊗ y_t ⊗ γ`。
* `S2`：`x_t ⊗ β ⊗ z_t`、極限 `e_{blk t} ⊗ β ⊗ z_t`。
* `T3`：`u ⊗ y_t ⊗ z_t`（第一因子を動かす列、通常列を含む）。
* `DQ`：差商の結合 `Σ_{u,j} w_{u j} (x_j ⊗ y_j ⊗ z_u - x_u ⊗ y_j ⊗ z_u)/(δ (s_j - s_u))`、
  極限 `Σ w_{u j} e_{nxt} ⊗ y_j ⊗ z_u`（`j = u` では第一因子を `e_{nxt}` へ動かす列）。
* `Rel`：`ε^0` の項が打ち消し合う関係（論文の (54) を `θ` で割った列と (55)）。
  極限 `-Σ_{u ≠ j} w_{u j} (V_j - V_u)/(s_j - s_u) ⊗ y_j ⊗ z_u`。
これらの極限が全空間を張れば `ComplexSpanD a b c |ι|`（`lemma733_limit`）。
論文の補題7.33 の「商 `⊕ V_g / im O_g` を張る」条件は、この極限の張る空間の計算に当たる。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- 単位ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ev (i : Fin a) : Fin a → ℂ := fun i' => if i' = i then 1 else 0

variable (blk : ι → Fin a) (nxt : Fin a → Fin a) (s : ι → ℂ) (Vx : ι → Fin a → ℂ)
  (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (N : ℕ)

/- 点の第一因子（`ε` の多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def XP (t : ι) : Fin a → ℂ[X] :=
  fun i => C (ev (blk t) i) + X ^ N * (C (s t * ev (nxt (blk t)) i) + X * C (Vx t i))

/- 接ベクトルの多項式結合。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def tanP (U : ι → Fin a → ℂ[X]) (Vv : ι → Fin b → ℂ[X]) (W : ι → Fin c → ℂ[X]) :
    Fin a × Fin b × Fin c → ℂ[X] :=
  fun ijk => ∑ t, (U t ijk.1 * (C (y t ijk.2.1) * C (z t ijk.2.2)) +
    XP blk nxt s Vx N t ijk.1 * (Vv t ijk.2.1 * C (z t ijk.2.2)) +
    XP blk nxt s Vx N t ijk.1 * (C (y t ijk.2.1) * W t ijk.2.2))

variable {blk nxt s Vx y z N}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_add (U U' : ι → Fin a → ℂ[X]) (Vv Vv' : ι → Fin b → ℂ[X]) (W W' : ι → Fin c → ℂ[X]) :
    tanP blk nxt s Vx y z N (U + U') (Vv + Vv') (W + W') =
      tanP blk nxt s Vx y z N U Vv W + tanP blk nxt s Vx y z N U' Vv' W' := by
  funext ijk; simp only [tanP, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_smul (q : ℂ[X]) (U : ι → Fin a → ℂ[X]) (Vv : ι → Fin b → ℂ[X]) (W : ι → Fin c → ℂ[X]) :
    tanP blk nxt s Vx y z N (q • U) (q • Vv) (q • W) = q • tanP blk nxt s Vx y z N U Vv W := by
  funext ijk; simp only [tanP, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_zero : tanP blk nxt s Vx y z N 0 0 0 = 0 := by
  funext ijk; simp [tanP]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_sum {κ : Type*} (S : Finset κ) (U : κ → ι → Fin a → ℂ[X]) (Vv : κ → ι → Fin b → ℂ[X])
    (W : κ → ι → Fin c → ℂ[X]) :
    tanP blk nxt s Vx y z N (∑ k ∈ S, U k) (∑ k ∈ S, Vv k) (∑ k ∈ S, W k) =
      ∑ k ∈ S, tanP blk nxt s Vx y z N (U k) (Vv k) (W k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tanP_zero]
  | insert k S hk ih => simp only [sum_insert hk, tanP_add, ih]

/- 一点だけの係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def single1 {n : ℕ} (t0 : ι) (f : Fin n → ℂ[X]) : ι → Fin n → ℂ[X] := fun t => if t = t0 then f else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_single3 (t0 : ι) (u : Fin a → ℂ[X]) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (single1 t0 u) 0 0 ijk = u ijk.1 * (C (y t0 ijk.2.1) * C (z t0 ijk.2.2)) := by
  simp only [tanP, single1, Pi.zero_apply, mul_zero, zero_mul, add_zero]
  rw [sum_eq_single t0 (fun t _ ht => by simp [ht]) (by simp)]; simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_single2 (t0 : ι) (β : Fin b → ℂ[X]) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N 0 (single1 t0 β) 0 ijk =
      XP blk nxt s Vx N t0 ijk.1 * (β ijk.2.1 * C (z t0 ijk.2.2)) := by
  simp only [tanP, single1, Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
  rw [sum_eq_single t0 (fun t _ ht => by simp [ht]) (by simp)]; simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_single1 (t0 : ι) (γ : Fin c → ℂ[X]) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N 0 0 (single1 t0 γ) ijk =
      XP blk nxt s Vx N t0 ijk.1 * (C (y t0 ijk.2.1) * γ ijk.2.2) := by
  simp only [tanP, single1, Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add]
  rw [sum_eq_single t0 (fun t _ ht => by simp [ht]) (by simp)]; simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem XP_sub (t t' : ι) (hb : blk t = blk t') (i : Fin a) :
    XP blk nxt s Vx N t i - XP blk nxt s Vx N t' i =
      X ^ N * (C ((s t - s t') * ev (nxt (blk t)) i) + X * C (Vx t i - Vx t' i)) := by
  simp only [XP, hb, C_sub, C_mul, sub_mul]; ring

/-! ### 差商の対 -/

/- 対 `(u, j)` の差商の係数（`j = u` は第一因子を `e_{nxt}` へ）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def pairU (wm : ι → ι → ℂ) (u j : ι) : ι → Fin a → ℂ[X] :=
  if j = u then single1 u (fun i => C (wm u u) * X ^ N * C (ev (nxt (blk u)) i)) else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def pairV (wm : ι → ι → ℂ) (u j : ι) : ι → Fin b → ℂ[X] :=
  if j = u then 0 else single1 u (fun k => -(C (wm u j / (s j - s u)) * C (y j k)))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def pairW (wm : ι → ι → ℂ) (u j : ι) : ι → Fin c → ℂ[X] :=
  if j = u then 0 else single1 j (fun k => C (wm u j / (s j - s u)) * C (z u k))

/- 差商の係数の条件：`w_{u j} ≠ 0`（`j ≠ u`）なら同じ番号で傾きが異なる。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def WmOK (blk : ι → Fin a) (s : ι → ℂ) (wm : ι → ι → ℂ) : Prop :=
  ∀ u j, j ≠ u → wm u j ≠ 0 → blk j = blk u ∧ s j ≠ s u

/- 対の極限の二つの部分。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def pair0 (blk : ι → Fin a) (nxt : Fin a → Fin a) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (u j : ι) : Fin a × Fin b × Fin c → ℂ :=
  fun ijk => wm u j * (ev (nxt (blk j)) ijk.1 * (y j ijk.2.1 * z u ijk.2.2))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def pair1 (s : ι → ℂ) (Vx : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (wm : ι → ι → ℂ) (u j : ι) : Fin a × Fin b × Fin c → ℂ :=
  fun ijk => if j = u then 0 else
    wm u j / (s j - s u) * ((Vx j ijk.1 - Vx u ijk.1) * (y j ijk.2.1 * z u ijk.2.2))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_pair (wm : ι → ι → ℂ) (hwm : WmOK blk s wm) (u j : ι) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (pairU (blk := blk) (nxt := nxt) (N := N) wm u j)
      (pairV (s := s) (y := y) wm u j) (pairW (s := s) (z := z) wm u j) ijk =
      X ^ N * (C (pair0 blk nxt y z wm u j ijk) + X * C (pair1 s Vx y z wm u j ijk)) := by
  by_cases hju : j = u
  · subst hju
    simp only [pairU, pairV, pairW, if_true, pair0, pair1]
    rw [tanP_single3]; simp only [C_mul, C_0, mul_zero, add_zero]; ring
  · simp only [pairU, pairV, pairW, hju, if_false, pair0, pair1]
    have e : tanP blk nxt s Vx y z N 0 (single1 u (fun k => -(C (wm u j / (s j - s u)) * C (y j k))))
        (single1 j (fun k => C (wm u j / (s j - s u)) * C (z u k))) ijk =
        tanP blk nxt s Vx y z N 0 (single1 u (fun k => -(C (wm u j / (s j - s u)) * C (y j k)))) 0 ijk +
        tanP blk nxt s Vx y z N 0 0 (single1 j (fun k => C (wm u j / (s j - s u)) * C (z u k))) ijk := by
      rw [← Pi.add_apply (tanP blk nxt s Vx y z N 0 _ 0), ← tanP_add]; simp
    rw [e, tanP_single2, tanP_single1]
    by_cases hw : wm u j = 0
    · simp [hw]
    · obtain ⟨hb, hs⟩ := hwm u j hju hw
      have hsu : s j - s u ≠ 0 := sub_ne_zero.mpr hs
      have hx := XP_sub (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (N := N) j u hb ijk.1
      have : XP blk nxt s Vx N u ijk.1 * (-(C (wm u j / (s j - s u)) * C (y j ijk.2.1)) * C (z u ijk.2.2)) +
          XP blk nxt s Vx N j ijk.1 * (C (y j ijk.2.1) * (C (wm u j / (s j - s u)) * C (z u ijk.2.2))) =
          (XP blk nxt s Vx N j ijk.1 - XP blk nxt s Vx N u ijk.1) *
            (C (wm u j / (s j - s u)) * (C (y j ijk.2.1) * C (z u ijk.2.2))) := by ring
      rw [this, hx]
      have hc : C (wm u j / (s j - s u)) * C (s j - s u) = C (wm u j) := by
        rw [← C_mul, div_mul_cancel₀ _ hsu]
      simp only [C_mul, C_sub] at hc ⊢
      rw [hb]
      linear_combination (X ^ N * (C (ev (nxt (blk u)) ijk.1) * (C (y j ijk.2.1) * C (z u ijk.2.2)))) * hc

/-! ### 関係の列 -/

/- `x_t = e_{blk t} + ε^N R_t`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def RP (t : ι) : Fin a → ℂ[X] :=
  fun i => C (s t * ev (nxt (blk t)) i) + X * C (Vx t i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem XP_eq (t : ι) (i : Fin a) :
    XP blk nxt s Vx N t i = C (ev (blk t) i) + X ^ N * RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) t i := rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem XP_eval0 (hN : 1 ≤ N) (t : ι) (i : Fin a) : (XP blk nxt s Vx N t i).eval 0 = ev (blk t) i := by
  simp [XP, zero_pow (by omega : N ≠ 0)]

/- 三つの和の接ベクトル（`T3` 部分、`S2` 部分、`S1` 部分）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_sum3 (lam : ι → Fin a → ℂ) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (∑ α, single1 α (fun i => C (lam α i))) 0 0 ijk =
      C (∑ α, lam α ijk.1 * (y α ijk.2.1 * z α ijk.2.2)) := by
  have := congrFun (tanP_sum (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) (N := N)
    univ (fun α => single1 α (fun i => C (lam α i))) (fun _ => 0) (fun _ => 0)) ijk
  simp only [sum_const_zero, Finset.sum_apply] at this
  rw [this, map_sum]
  simp only [tanP_single3, map_mul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_sum2 (β : ι → Fin b → ℂ) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N 0 (∑ j, single1 j (fun k => C (β j k))) 0 ijk =
      C (∑ j, ev (blk j) ijk.1 * (β j ijk.2.1 * z j ijk.2.2)) +
        X ^ N * ∑ j, RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) j ijk.1 *
          (C (β j ijk.2.1) * C (z j ijk.2.2)) := by
  have := congrFun (tanP_sum (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) (N := N)
    univ (fun _ => 0) (fun j => single1 j (fun k => C (β j k))) (fun _ => 0)) ijk
  simp only [sum_const_zero, Finset.sum_apply] at this
  rw [this, map_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun _ _ => ?_)
  rw [tanP_single2, XP_eq]; simp only [map_mul]; ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_sum1 (γ : ι → Fin c → ℂ) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N 0 0 (∑ j, single1 j (fun l => C (γ j l))) ijk =
      C (∑ j, ev (blk j) ijk.1 * (y j ijk.2.1 * γ j ijk.2.2)) +
        X ^ N * ∑ j, RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) j ijk.1 *
          (C (y j ijk.2.1) * C (γ j ijk.2.2)) := by
  have := congrFun (tanP_sum (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) (N := N)
    univ (fun _ => 0) (fun _ => 0) (fun j => single1 j (fun l => C (γ j l)))) ijk
  simp only [sum_const_zero, Finset.sum_apply] at this
  rw [this, map_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun _ _ => ?_)
  rw [tanP_single1, XP_eq]; simp only [map_mul]; ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_pairs (wm : ι → ι → ℂ) (hwm : WmOK blk s wm) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (∑ uj : ι × ι, pairU (blk := blk) (nxt := nxt) (N := N) wm uj.1 uj.2)
      (∑ uj : ι × ι, pairV (s := s) (y := y) wm uj.1 uj.2)
      (∑ uj : ι × ι, pairW (s := s) (z := z) wm uj.1 uj.2) ijk =
      X ^ N * (C (∑ uj : ι × ι, pair0 blk nxt y z wm uj.1 uj.2 ijk) +
        X * C (∑ uj : ι × ι, pair1 s Vx y z wm uj.1 uj.2 ijk)) := by
  rw [tanP_sum, Finset.sum_apply, map_sum, map_sum, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl (fun uj _ => by rw [tanP_pair wm hwm])

/-! ### 点の付け替えと極限原理 -/

/- 点の添字が一般の有限型の接写像。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def tanMapI (x : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) :
    ((ι → Fin a → ℂ) × (ι → Fin b → ℂ) × (ι → Fin c → ℂ)) →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) where
  toFun uvw := fun ijk => ∑ t, (uvw.1 t ijk.1 * (y t ijk.2.1 * z t ijk.2.2) +
    x t ijk.1 * (uvw.2.1 t ijk.2.1 * z t ijk.2.2) + x t ijk.1 * (y t ijk.2.1 * uvw.2.2 t ijk.2.2))
  map_add' p q := by
    funext ijk; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  map_smul' r p := by
    funext ijk; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complexSpan_of_rangeI (x : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (h : LinearMap.range (tanMapI x y z) = ⊤) : ComplexSpanD a b c (Fintype.card ι) := by
  set e := Fintype.equivFin ι
  refine ⟨fun t => x (e.symm t), fun t => y (e.symm t), fun t => z (e.symm t), fun T => ?_⟩
  obtain ⟨uvw, huvw⟩ := (LinearMap.range_eq_top.mp h) (fun ijk => T ijk.1 ijk.2.1 ijk.2.2)
  refine ⟨fun t => uvw.1 (e.symm t), fun t => uvw.2.1 (e.symm t), fun t => uvw.2.2 (e.symm t),
    fun i j k => ?_⟩
  have := congrFun huvw (i, j, k)
  simp only [tanMapI, LinearMap.coe_mk, AddHom.coe_mk] at this
  rw [← this]
  exact (Equiv.sum_comp e.symm (fun t => uvw.1 t i * (y t j * z t k) +
    x t i * (uvw.2.1 t j * z t k) + x t i * (y t j * uvw.2.2 t k))).symm

/- 一般の多項式結合の極限原理（`tanP` 版）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complexSpan_of_tanP {κ : Type*} [Fintype κ] (U : κ → ι → Fin a → ℂ[X])
    (Vv : κ → ι → Fin b → ℂ[X]) (W : κ → ι → Fin c → ℂ[X]) (V' : κ → Fin a × Fin b × Fin c → ℂ[X])
    (e : κ → ℕ) (hV : ∀ k ijk, tanP blk nxt s Vx y z N (U k) (Vv k) (W k) ijk = X ^ e k * V' k ijk)
    (hspan : span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  obtain ⟨ε, -, -, hε⟩ := exists_finrank_span_ge_of_limit
    (fun k ijk => tanP blk nxt s Vx y z N (U k) (Vv k) (W k) ijk) V' e hV ∅
  set x : ι → Fin a → ℂ := fun t i => (XP blk nxt s Vx N t i).eval ε
  apply complexSpan_of_rangeI x y z
  have hsub : span ℂ (Set.range fun k => fun ijk =>
      (tanP blk nxt s Vx y z N (U k) (Vv k) (W k) ijk).eval ε) ≤ LinearMap.range (tanMapI x y z) := by
    rw [span_le]
    rintro _ ⟨k, rfl⟩
    refine ⟨(fun t i => (U k t i).eval ε, fun t j => (Vv k t j).eval ε, fun t l => (W k t l).eval ε), ?_⟩
    funext ijk
    simp only [tanMapI, LinearMap.coe_mk, AddHom.coe_mk, tanP, eval_finsetSum, eval_add, eval_mul,
      eval_C, x]
  have hfull : finrank ℂ (Fin a × Fin b × Fin c → ℂ) ≤ finrank ℂ (LinearMap.range (tanMapI x y z)) := by
    have h1 : finrank ℂ (span ℂ (Set.range fun k => fun ijk => (V' k ijk).eval 0)) =
        finrank ℂ (Fin a × Fin b × Fin c → ℂ) := by rw [hspan, finrank_top]
    rw [← h1]
    exact hε.trans (Submodule.finrank_mono hsub)
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hfull)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_split3 (U : ι → Fin a → ℂ[X]) (Vv : ι → Fin b → ℂ[X]) (W : ι → Fin c → ℂ[X]) :
    tanP blk nxt s Vx y z N U Vv W =
      tanP blk nxt s Vx y z N U 0 0 + tanP blk nxt s Vx y z N 0 Vv 0 + tanP blk nxt s Vx y z N 0 0 W := by
  funext ijk; simp only [tanP, Pi.add_apply, Pi.zero_apply, zero_mul, mul_zero, add_zero, zero_add,
    ← sum_add_distrib]

/-! ### 補題7.33 の極限形 -/

/- 関係の列の係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def relU (lam : ι → Fin a → ℂ) (wm : ι → ι → ℂ) : ι → Fin a → ℂ[X] :=
  (X ^ N : ℂ[X]) • (∑ α, single1 α (fun i => C (lam α i))) +
    (-1 : ℂ[X]) • ∑ uj : ι × ι, pairU (blk := blk) (nxt := nxt) (N := N) wm uj.1 uj.2
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def relV (β : ι → Fin b → ℂ) (wm : ι → ι → ℂ) : ι → Fin b → ℂ[X] :=
  (-(X ^ N) : ℂ[X]) • (∑ j, single1 j (fun k => C (β j k))) +
    (-1 : ℂ[X]) • ∑ uj : ι × ι, pairV (s := s) (y := y) wm uj.1 uj.2
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def relW (γ : ι → Fin c → ℂ) (wm : ι → ι → ℂ) : ι → Fin c → ℂ[X] :=
  (-(X ^ N) : ℂ[X]) • (∑ j, single1 j (fun l => C (γ j l))) +
    (-1 : ℂ[X]) • ∑ uj : ι × ι, pairW (s := s) (z := z) wm uj.1 uj.2

/- 関係の列の余り。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def relE (γ : ι → Fin c → ℂ) (β : ι → Fin b → ℂ) (ijk : Fin a × Fin b × Fin c) : ℂ[X] :=
  (∑ j, RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) j ijk.1 * (C (y j ijk.2.1) * C (γ j ijk.2.2))) +
    ∑ j, RP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) j ijk.1 * (C (β j ijk.2.1) * C (z j ijk.2.2))

/- 打ち消しの条件。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def RelOK (blk : ι → Fin a) (nxt : Fin a → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (lam : ι → Fin a → ℂ) (γ : ι → Fin c → ℂ) (β : ι → Fin b → ℂ) (wm : ι → ι → ℂ) : Prop :=
  ∀ ijk : Fin a × Fin b × Fin c,
    (∑ α, lam α ijk.1 * (y α ijk.2.1 * z α ijk.2.2)) -
      (∑ j, ev (blk j) ijk.1 * (β j ijk.2.1 * z j ijk.2.2)) -
      (∑ j, ev (blk j) ijk.1 * (y j ijk.2.1 * γ j ijk.2.2)) -
      (∑ uj : ι × ι, pair0 blk nxt y z wm uj.1 uj.2 ijk) = 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_lin4 (q1 q2 q3 q4 : ℂ[X]) (A3 PU : ι → Fin a → ℂ[X]) (B PV : ι → Fin b → ℂ[X])
    (G PW : ι → Fin c → ℂ[X]) (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (q1 • A3 + q4 • PU) (q2 • B + q4 • PV) (q3 • G + q4 • PW) ijk =
      q1 * tanP blk nxt s Vx y z N A3 0 0 ijk + q2 * tanP blk nxt s Vx y z N 0 B 0 ijk +
        q3 * tanP blk nxt s Vx y z N 0 0 G ijk + q4 * tanP blk nxt s Vx y z N PU PV PW ijk := by
  simp only [tanP, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tanP_rel (hN : 1 ≤ N) (lam : ι → Fin a → ℂ) (γ : ι → Fin c → ℂ) (β : ι → Fin b → ℂ)
    (wm : ι → ι → ℂ) (hwm : WmOK blk s wm) (hrel : RelOK blk nxt y z lam γ β wm)
    (ijk : Fin a × Fin b × Fin c) :
    tanP blk nxt s Vx y z N (relU (blk := blk) (nxt := nxt) (N := N) lam wm)
      (relV (s := s) (y := y) (N := N) β wm) (relW (s := s) (z := z) (N := N) γ wm) ijk =
      X ^ (N + 1) * (-(X ^ (N - 1) * relE (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y)
        (z := z) γ β ijk) - C (∑ uj : ι × ι, pair1 s Vx y z wm uj.1 uj.2 ijk)) := by
  unfold relU relV relW
  rw [tanP_lin4, tanP_sum3, tanP_sum2, tanP_sum1, tanP_pairs wm hwm]
  have h := hrel ijk
  have hC : C (∑ α, lam α ijk.1 * (y α ijk.2.1 * z α ijk.2.2)) =
      C (∑ j, ev (blk j) ijk.1 * (β j ijk.2.1 * z j ijk.2.2)) +
        C (∑ j, ev (blk j) ijk.1 * (y j ijk.2.1 * γ j ijk.2.2)) +
        C (∑ uj : ι × ι, pair0 blk nxt y z wm uj.1 uj.2 ijk) := by
    rw [← map_add, ← map_add]; congr 1; linear_combination h
  rw [hC]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [relE, show M + 1 - 1 = M by omega]
  ring

/- **補題7.33 の極限形。** 五種の列の極限が全空間を張れば `S_r`（`ComplexSpanD`）が成り立つ。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lemma733_limit (hN : 2 ≤ N)
    {κ1 κ2 κ3 κ4 κ5 : Type*} [Fintype κ1] [Fintype κ2] [Fintype κ3] [Fintype κ4] [Fintype κ5]
    (t1 : κ1 → ι) (γ1 : κ1 → Fin c → ℂ) (t2 : κ2 → ι) (β2 : κ2 → Fin b → ℂ)
    (t3 : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm4 : κ4 → ι → ι → ℂ) (h4 : ∀ k, WmOK blk s (wm4 k))
    (wm5 : κ5 → ι → ι → ℂ) (h5 : ∀ k, WmOK blk s (wm5 k)) (lam5 : κ5 → ι → Fin a → ℂ)
    (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan : span ℂ (Set.range (Sum.elim (fun k ijk => ev (blk (t1 k)) ijk.1 * (y (t1 k) ijk.2.1 * γ1 k ijk.2.2))
      (Sum.elim (fun k ijk => ev (blk (t2 k)) ijk.1 * (β2 k ijk.2.1 * z (t2 k) ijk.2.2))
      (Sum.elim (fun k ijk => u3 k ijk.1 * (y (t3 k) ijk.2.1 * z (t3 k) ijk.2.2))
      (Sum.elim (fun k ijk => ∑ uj : ι × ι, pair0 blk nxt y z (wm4 k) uj.1 uj.2 ijk)
        (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)))) :
        κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → Fin a × Fin b × Fin c → ℂ)) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let U : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → ι → Fin a → ℂ[X] :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun k => single1 (t3 k) (fun i => C (u3 k i)))
      (Sum.elim (fun k => ∑ uj : ι × ι, pairU (blk := blk) (nxt := nxt) (N := N) (wm4 k) uj.1 uj.2)
        (fun k => relU (blk := blk) (nxt := nxt) (N := N) (lam5 k) (wm5 k)))))
  let Vv : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → ι → Fin b → ℂ[X] :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => single1 (t2 k) (fun j => C (β2 k j))) (Sum.elim (fun _ => 0)
      (Sum.elim (fun k => ∑ uj : ι × ι, pairV (s := s) (y := y) (wm4 k) uj.1 uj.2)
        (fun k => relV (s := s) (y := y) (N := N) (β5 k) (wm5 k)))))
  let W : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → ι → Fin c → ℂ[X] :=
    Sum.elim (fun k => single1 (t1 k) (fun l => C (γ1 k l))) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (Sum.elim (fun k => ∑ uj : ι × ι, pairW (s := s) (z := z) (wm4 k) uj.1 uj.2)
        (fun k => relW (s := s) (z := z) (N := N) (γ5 k) (wm5 k)))))
  let e : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → ℕ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => N) (fun _ => N + 1))))
  let V' : κ1 ⊕ κ2 ⊕ κ3 ⊕ κ4 ⊕ κ5 → Fin a × Fin b × Fin c → ℂ[X] :=
    Sum.elim (fun k ijk => tanP blk nxt s Vx y z N 0 0 (single1 (t1 k) (fun l => C (γ1 k l))) ijk)
      (Sum.elim (fun k ijk => tanP blk nxt s Vx y z N 0 (single1 (t2 k) (fun j => C (β2 k j))) 0 ijk)
      (Sum.elim (fun k ijk => tanP blk nxt s Vx y z N (single1 (t3 k) (fun i => C (u3 k i))) 0 0 ijk)
      (Sum.elim (fun k ijk => C (∑ uj : ι × ι, pair0 blk nxt y z (wm4 k) uj.1 uj.2 ijk) +
          X * C (∑ uj : ι × ι, pair1 s Vx y z (wm4 k) uj.1 uj.2 ijk))
        (fun k ijk => -(X ^ (N - 1) * relE (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y)
          (z := z) (γ5 k) (β5 k) ijk) - C (∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)))))
  refine complexSpan_of_tanP (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) (N := N)
    U Vv W V' e (fun k ijk => ?_) ?_
  · rcases k with k | k | k | k | k
    · simp [U, Vv, W, e, V']
    · simp [U, Vv, W, e, V']
    · simp [U, Vv, W, e, V']
    · exact tanP_pairs (wm4 k) (h4 k) ijk
    · exact tanP_rel (by omega) (lam5 k) (γ5 k) (β5 k) (wm5 k) (h5 k) (hrel k) ijk
  · convert hspan using 3
    funext k ijk
    rcases k with k | k | k | k | k
    · simp only [V', Sum.elim_inl]
      rw [tanP_single1, eval_mul, XP_eval0 (by omega)]; simp
    · simp only [V', Sum.elim_inr, Sum.elim_inl]
      rw [tanP_single2, eval_mul, XP_eval0 (by omega)]; simp
    · simp only [V', Sum.elim_inr, Sum.elim_inl]
      rw [tanP_single3]; simp
    · simp only [V', Sum.elim_inr, Sum.elim_inl]; simp [eval_finsetSum]
    · simp only [V', Sum.elim_inr]
      simp [zero_pow (by omega : N - 1 ≠ 0), eval_finsetSum]

end RectangularH3.DuetU2
end

/- DuetU2.Lemma733Q -/
section
/-!
# 第7.77節 補題7.33（商の形）

`lemma733_limit` の仮定（五種の列の極限が全空間を張る）を、論文の形
「第三因子・第二因子を動かす列と差商の第一部分を除いた商 `⊕_g V_g` を、通常列と関係の列が張る」
に直す。成分 `g` の商は `P_g ⊗ Q_g`（行列 `P_g : K_g × b`、`Q_g : ℓ_g × c`、どちらも全射）で表す。

除く部分空間が商写像の核を含むための条件（論文の第7.77節の階数条件）:
* `P_g` の核は番号 `g` の点の第二ベクトルで張られる（`im Y_g`）。
* `Q_g` の核は番号 `g` と、`nxt` で `g` に移る番号の点の第三ベクトルで張られる（`[Z_g Z_{g-1}]`）。
* `nxt (blk u) = g` の各点 `u` で、同じ番号の点（`u` 自身と傾きの異なる点）の第二ベクトルと
  `im Y_g` の和が全体（`F_i` の全射性）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- `e_g ⊗ β ⊗ γ`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def t3 (g : Fin a) (β : Fin b → ℂ) (γ : Fin c → ℂ) : Fin a × Fin b × Fin c → ℂ :=
  fun ijk => ev g ijk.1 * (β ijk.2.1 * γ ijk.2.2)

/- 第三因子について線形。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def t3L (g : Fin a) (β : Fin b → ℂ) : (Fin c → ℂ) →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) where
  toFun γ := t3 g β γ
  map_add' _ _ := by funext ijk; simp only [t3, Pi.add_apply]; ring
  map_smul' _ _ := by funext ijk; simp only [t3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/- 第二因子について線形。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def t3R (g : Fin a) (γ : Fin c → ℂ) : (Fin b → ℂ) →ₗ[ℂ] (Fin a × Fin b × Fin c → ℂ) where
  toFun β := t3 g β γ
  map_add' _ _ := by funext ijk; simp only [t3, Pi.add_apply]; ring
  map_smul' _ _ := by funext ijk; simp only [t3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable {K ℓ : Fin a → ℕ}

/- 商写像 `⊕_g P_g ⊗ Q_g`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def PiQ (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ) :
    (Fin a × Fin b × Fin c → ℂ) →ₗ[ℂ] ((g : Fin a) → Fin (K g) → Fin (ℓ g) → ℂ) where
  toFun v g k l := ∑ j, ∑ m, P g k j * Q g l m * v (g, j, m)
  map_add' _ _ := by
    funext g k l; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    funext g k l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/- 単位ベクトル（一般の長さ）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def eu {n : ℕ} (j : Fin n) : Fin n → ℂ := fun j' => if j' = j then 1 else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem vec_eq_sum_eu {n : ℕ} (v : Fin n → ℂ) : v = ∑ j, v j • eu j := by
  funext j'; simp [eu, Finset.sum_apply]

/- 核の分解：`P_g ⊗ Q_g` の核の元は、`P_g` の核と全体の積、全体と `Q_g` の核の積の和。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ker_PiQ_le (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec) (S : Submodule ℂ (Fin a × Fin b × Fin c → ℂ))
    (hP0 : ∀ g y γ, (P g).mulVec y = 0 → t3 g y γ ∈ S)
    (hQ0 : ∀ g β z, (Q g).mulVec z = 0 → t3 g β z ∈ S) :
    LinearMap.ker (PiQ P Q) ≤ S := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  -- 右逆
  choose Rv hRv using fun g (l : Fin (ℓ g)) => hQ g (eu l)
  have hQR : ∀ g (l' l : Fin (ℓ g)), ∑ m, Q g l' m * Rv g l m = if l' = l then 1 else 0 := by
    intro g l' l
    have := congrFun (hRv g l) l'
    simpa [Matrix.mulVec, dotProduct, eu] using this
  -- 成分ごとの行列と分解
  let VQ : ∀ g, Fin b → Fin (ℓ g) → ℂ := fun g j l => ∑ m, v (g, j, m) * Q g l m
  let row : ∀ g, Fin b → Fin c → ℂ := fun g j m => v (g, j, m) - ∑ l, VQ g j l * Rv g l m
  have hrow : ∀ g j, (Q g).mulVec (row g j) = 0 := by
    intro g j; funext l'
    simp only [Matrix.mulVec, dotProduct, row, mul_sub, sum_sub_distrib, mul_sum, Pi.zero_apply]
    rw [sum_comm (s := univ) (t := univ)]
    have : ∑ l, ∑ m, Q g l' m * (VQ g j l * Rv g l m) = VQ g j l' := by
      simp_rw [show ∀ l m, Q g l' m * (VQ g j l * Rv g l m) = VQ g j l * (Q g l' m * Rv g l m)
        from fun _ _ => by ring, ← mul_sum, hQR]
      simp
    rw [this]; simp only [VQ]; rw [sub_eq_zero]
    exact sum_congr rfl (fun _ _ => by ring)
  have hcol : ∀ g l, (P g).mulVec (fun j => VQ g j l) = 0 := by
    intro g l; funext k
    have := congrFun (congrFun (congrFun hv g) k) l
    simp only [PiQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, VQ, mul_sum, Pi.zero_apply]
    rw [← this]; exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have hdec : v = ∑ g, ((∑ j, t3 g (eu j) (row g j)) + ∑ l, t3 g (fun j => VQ g j l) (Rv g l)) := by
    funext ijk
    obtain ⟨i, j, m⟩ := ijk
    simp only [Finset.sum_apply, Pi.add_apply, t3, ev, eu, row]
    rw [sum_eq_single i (fun g _ hg => by simp [Ne.symm hg]) (by simp)]
    simp only [if_true, one_mul, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    ring
  rw [hdec]
  refine sum_mem (fun g _ => add_mem (sum_mem (fun j _ => hQ0 g _ _ (hrow g j)))
    (sum_mem (fun l _ => hP0 g _ _ (hcol g l))))

/- 抽象的な原理：核を含む部分空間と、像が全体を張る列から、全体が張られる。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem span_top_of_quot {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (L : E →ₗ[ℂ] F) (S0 : Submodule ℂ E) (T : Set E) (hker : LinearMap.ker L ≤ S0)
    (hT : span ℂ (L '' T) = ⊤) : S0 ⊔ span ℂ T = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h1 : L v ∈ span ℂ (L '' T) := hT ▸ mem_top
  rw [← Submodule.map_span] at h1
  obtain ⟨t, ht, htv⟩ := h1
  have : v - t ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, map_sub, htv, sub_self]
  have hv : v = (v - t) + t := by abel
  rw [hv]
  exact add_mem (mem_sup_left (hker this)) (mem_sup_right ht)

/- 有効な差商の対の指示関数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def wmInd (blk : ι → Fin a) (s : ι → ℂ) (uj : ι × ι) : ι → ι → ℂ := by
  classical
  exact fun u j => if u = uj.1 ∧ j = uj.2 ∧ (j = u ∨ (blk j = blk u ∧ s j ≠ s u)) then 1 else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wmInd_ok (blk : ι → Fin a) (s : ι → ℂ) (uj : ι × ι) : WmOK blk s (wmInd blk s uj) := by
  intro u j hju hw
  simp only [wmInd] at hw
  split_ifs at hw with h
  · exact h.2.2.resolve_left hju
  · exact absurd rfl hw

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_pair0_wmInd (blk : ι → Fin a) (nxt : Fin a → Fin a) (s : ι → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (u j : ι) (hv : j = u ∨ (blk j = blk u ∧ s j ≠ s u)) :
    (fun ijk => ∑ uj : ι × ι, pair0 blk nxt y z (wmInd blk s (u, j)) uj.1 uj.2 ijk) =
      t3 (nxt (blk j)) (y j) (z u) := by
  funext ijk
  rw [sum_eq_single (u, j)]
  · simp [pair0, wmInd, hv, t3]
  · intro uj _ huj
    simp only [pair0, wmInd]
    rw [if_neg]; · ring
    rintro ⟨h1, h2, -⟩; exact huj (Prod.ext h1 h2)
  · simp

/- **補題7.33（商の形、核との和で述べる版）。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lemma733_quotK {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a) (nxt : Fin a → Fin a) (s : ι → ℂ)
    (Vx : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔
      span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    {κ3 κ5 : Type*} [Fintype κ3] [Fintype κ5] (t3i : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm5 : κ5 → ι → ι → ℂ) (h5 : ∀ k, WmOK blk s (wm5 k)) (lam5 : κ5 → ι → Fin a → ℂ)
    (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan : LinearMap.ker (PiQ P Q) ⊔ span ℂ (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  refine lemma733_limit (blk := blk) (nxt := nxt) (s := s) (Vx := Vx) (y := y) (z := z) hN
    (fun tm : ι × Fin c => tm.1) (fun tm => eu tm.2) (fun tm : ι × Fin b => tm.1) (fun tm => eu tm.2)
    t3i u3 (fun uj : ι × ι => wmInd blk s uj) (fun uj => wmInd_ok blk s uj)
    wm5 h5 lam5 γ5 β5 hrel ?_
  set Fam := (Sum.elim (fun (k : ι × Fin c) (ijk : Fin a × Fin b × Fin c) =>
      ev (blk k.1) ijk.1 * (y k.1 ijk.2.1 * eu k.2 ijk.2.2))
    (Sum.elim (fun (k : ι × Fin b) (ijk : Fin a × Fin b × Fin c) =>
      ev (blk k.1) ijk.1 * (eu k.2 ijk.2.1 * z k.1 ijk.2.2))
    (Sum.elim (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2))
    (Sum.elim (fun (k : ι × ι) ijk => ∑ uj : ι × ι, pair0 blk nxt y z (wmInd blk s k) uj.1 uj.2 ijk)
      (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)))) :
    (ι × Fin c) ⊕ (ι × Fin b) ⊕ κ3 ⊕ (ι × ι) ⊕ κ5 → Fin a × Fin b × Fin c → ℂ) with hFam
  set S := span ℂ (Set.range Fam)
  -- 生成元が S に入る
  have hS1 : ∀ t m, t3 (blk t) (y t) (eu m) ∈ S := fun t m =>
    subset_span ⟨Sum.inl (t, m), rfl⟩
  have hS2 : ∀ t j, t3 (blk t) (eu j) (z t) ∈ S := fun t j =>
    subset_span ⟨Sum.inr (Sum.inl (t, j)), rfl⟩
  have hS4 : ∀ u j, (j = u ∨ (blk j = blk u ∧ s j ≠ s u)) → t3 (nxt (blk j)) (y j) (z u) ∈ S := by
    intro u j hv
    rw [← sum_pair0_wmInd blk nxt s y z u j hv]
    exact subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl (u, j)))), rfl⟩
  -- 双線形の閉包
  have hS1' : ∀ t γ, t3 (blk t) (y t) γ ∈ S := by
    intro t γ
    have : t3 (blk t) (y t) γ = t3L (blk t) (y t) γ := rfl
    rw [this, vec_eq_sum_eu γ, map_sum]
    exact sum_mem (fun m _ => by rw [map_smul]; exact smul_mem _ _ (hS1 t m))
  have hS2' : ∀ t β, t3 (blk t) β (z t) ∈ S := by
    intro t β
    have : t3 (blk t) β (z t) = t3R (blk t) (z t) β := rfl
    rw [this, vec_eq_sum_eu β, map_sum]
    exact sum_mem (fun m _ => by rw [map_smul]; exact smul_mem _ _ (hS2 t m))
  have hY : ∀ g y' γ, y' ∈ span ℂ (y '' {t | blk t = g}) → t3 g y' γ ∈ S := by
    intro g y' γ hy
    have : span ℂ (y '' {t | blk t = g}) ≤ S.comap (t3R g γ) := by
      rw [span_le]; rintro _ ⟨t, ht, rfl⟩
      show t3 g (y t) γ ∈ S
      rw [← show blk t = g from ht]; exact hS1' t γ
    exact this hy
  have hZu : ∀ u β, t3 (nxt (blk u)) β (z u) ∈ S := by
    intro u β
    have hβ : β ∈ span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔
        span ℂ (y '' {t | blk t = nxt (blk u)}) := (hF u) ▸ mem_top
    have : span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔
        span ℂ (y '' {t | blk t = nxt (blk u)}) ≤ S.comap (t3R (nxt (blk u)) (z u)) := by
      apply sup_le
      · rw [span_le]; rintro _ ⟨j, hj, rfl⟩
        show t3 (nxt (blk u)) (y j) (z u) ∈ S
        have hb : blk j = blk u := by
          rcases hj with rfl | ⟨h, -⟩
          · rfl
          · exact h
        rw [← hb]; exact hS4 u j hj
      · rw [span_le]; rintro _ ⟨t, ht, rfl⟩
        show t3 (nxt (blk u)) (y t) (z u) ∈ S
        rw [← show blk t = nxt (blk u) from ht]; exact hS1' t (z u)
    exact this hβ
  have hZ : ∀ g β z', z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}) →
      t3 g β z' ∈ S := by
    intro g β z' hz
    have : span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}) ≤
        S.comap (t3L g β) := by
      apply sup_le
      · rw [span_le]; rintro _ ⟨t, ht, rfl⟩
        show t3 g β (z t) ∈ S
        rw [← show blk t = g from ht]; exact hS2' t β
      · rw [span_le]; rintro _ ⟨u, hu, rfl⟩
        show t3 g β (z u) ∈ S
        rw [← show nxt (blk u) = g from hu]; exact hZu u β
    exact this hz
  have hker : LinearMap.ker (PiQ P Q) ≤ S :=
    ker_PiQ_le P Q hQ S (fun g y' γ h => hY g y' γ (hYg g y' h))
      (fun g β z' h => hZ g β z' (hZg g z' h))
  have hT : (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk)) ⊆ Set.range Fam := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Sum.inr (Sum.inr (Sum.inl k)), rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr k))), rfl⟩
  rw [eq_top_iff, ← hspan]
  exact sup_le hker (span_mono hT)

/- **補題7.33（商の形）。** 通常列と関係の列の `⊕_g P_g ⊗ Q_g` による像が全体を張れば `S_r`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lemma733_quot {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a) (nxt : Fin a → Fin a) (s : ι → ℂ)
    (Vx : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ s j ≠ s u)}) ⊔
      span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    {κ3 κ5 : Type*} [Fintype κ3] [Fintype κ5] (t3i : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm5 : κ5 → ι → ι → ℂ) (h5 : ∀ k, WmOK blk s (wm5 k)) (lam5 : κ5 → ι → Fin a → ℂ)
    (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan : span ℂ (PiQ P Q '' (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k ijk => -∑ uj : ι × ι, pair1 s Vx y z (wm5 k) uj.1 uj.2 ijk))) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) :=
  lemma733_quotK (N := N) hN blk nxt s Vx y z P Q hQ hYg hZg hF t3i u3 wm5 h5 lam5 γ5 β5 hrel
    (span_top_of_quot (PiQ P Q) _ _ le_rfl hspan)

end RectangularH3.DuetU2
end

/- DuetU2.GroupLimit -/
section
/-!
# 第7.79節・第8.45節 組ごとの η 極限

同じ番号の点を組に分け、組ごとに相異なる中心 `lc` を与え、傾きを `s_t = lc_t + η uo_t`、
速度を `V_t = η vv_t` とする（`vv_t` は組の行き先方向）。`η → 0` で関係の列 `-Σ pair1` は、
組をまたぐ項が消え、同じ組の中の差商 `(vv_j - vv_u)/(uo_j - uo_u)` だけが残る（論文の (69)）。
極限で（核との和で）全空間を張れば、ある `η ≠ 0` で補題7.33（`lemma733_quotK`）が使える。

多項式の枠組みに乗せるため、関係の列に組をまたぐ傾きの差の積 `D(η)`（`D(0) ≠ 0`）を掛ける。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- 組をまたぐ対。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def crossP (lc : ι → ℂ) : Finset (ι × ι) := univ.filter (fun p => lc p.2 ≠ lc p.1)

/- 傾きの差 `s_{p.2} - s_{p.1}`（`η` の一次式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def facP (lc uo : ι → ℂ) (p : ι × ι) : ℂ[X] :=
  C (lc p.2 - lc p.1) + X * C (uo p.2 - uo p.1)

/- 組をまたぐ傾きの差の積。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def DP (lc uo : ι → ℂ) : ℂ[X] := ∏ p ∈ crossP lc, facP lc uo p

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem DP_eval0 (lc uo : ι → ℂ) : (DP lc uo).eval 0 ≠ 0 := by
  rw [DP, eval_prod, prod_ne_zero_iff]
  intro p hp
  simp only [crossP, mem_filter] at hp
  simp [facP, sub_ne_zero.mpr hp.2]

/- 関係の列（`D(η)` 倍）の一項。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def relTerm (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (uj : ι × ι) (ijk : Fin a × Fin b × Fin c) : ℂ[X] :=
  if uj.2 = uj.1 then 0 else
    if lc uj.2 = lc uj.1 then
      C (wm uj.1 uj.2 / (uo uj.2 - uo uj.1) *
        ((vv uj.2 ijk.1 - vv uj.1 ijk.1) * (y uj.2 ijk.2.1 * z uj.1 ijk.2.2))) * DP lc uo
    else
      C (wm uj.1 uj.2 * ((vv uj.2 ijk.1 - vv uj.1 ijk.1) * (y uj.2 ijk.2.1 * z uj.1 ijk.2.2))) * X *
        ∏ p ∈ (crossP lc).erase uj, facP lc uo p

/- 極限（`η = 0`）の関係の列：同じ組の中の差商だけ。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def lim0 (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (ijk : Fin a × Fin b × Fin c) : ℂ :=
  ∑ uj : ι × ι, if uj.2 = uj.1 ∨ lc uj.2 ≠ lc uj.1 then 0 else
    wm uj.1 uj.2 / (uo uj.2 - uo uj.1) * ((vv uj.2 ijk.1 - vv uj.1 ijk.1) * (y uj.2 ijk.2.1 * z uj.1 ijk.2.2))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem relTerm_eval0 (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (ijk : Fin a × Fin b × Fin c) :
    (∑ uj : ι × ι, relTerm lc uo vv y z wm uj ijk).eval 0 = (DP lc uo).eval 0 * lim0 lc uo vv y z wm ijk := by
  rw [eval_finsetSum, lim0, mul_sum]
  refine sum_congr rfl (fun uj _ => ?_)
  simp only [relTerm]
  by_cases h1 : uj.2 = uj.1
  · simp [h1]
  · by_cases h2 : lc uj.2 = lc uj.1
    · simp [h1, h2]; ring
    · simp [h1, h2]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem relTerm_eval (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (wm : ι → ι → ℂ) (η : ℂ) (hη : η ≠ 0)
    (hfac : ∀ p ∈ crossP lc, (facP lc uo p).eval η ≠ 0) (ijk : Fin a × Fin b × Fin c) :
    (∑ uj : ι × ι, relTerm lc uo vv y z wm uj ijk).eval η =
      (DP lc uo).eval η * ∑ uj : ι × ι, pair1 (fun t => lc t + η * uo t) (fun t i => η * vv t i) y z wm
        uj.1 uj.2 ijk := by
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl (fun uj _ => ?_)
  obtain ⟨u, j⟩ := uj
  simp only [relTerm, pair1]
  by_cases h1 : j = u
  · simp [h1]
  · simp only [h1, if_false]
    by_cases h2 : lc j = lc u
    · simp only [h2, if_true, eval_mul, eval_C]
      have e : lc u + η * uo j - (lc u + η * uo u) = η * (uo j - uo u) := by ring
      rw [e]
      by_cases h3 : uo j - uo u = 0
      · simp [h3]
      · field_simp
    · simp only [h2, if_false, eval_mul, eval_C, eval_X]
      have hmem : (u, j) ∈ crossP lc := by simp [crossP, h2]
      have hD : (DP lc uo).eval η = (facP lc uo (u, j)).eval η *
          (∏ p ∈ (crossP lc).erase (u, j), facP lc uo p).eval η := by
        rw [DP, ← mul_prod_erase _ _ hmem, eval_mul]
      have hf := hfac _ hmem
      have e : (facP lc uo (u, j)).eval η = lc j + η * uo j - (lc u + η * uo u) := by
        simp [facP]; ring
      rw [hD, ← e]
      field_simp

/- 比例した列は同じ空間を張る。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem span_range_smul {κ E : Type*} [AddCommGroup E] [Module ℂ E] (r : ℂ) (hr : r ≠ 0) (f : κ → E) :
    span ℂ (Set.range fun k => r • f k) = span ℂ (Set.range f) := by
  apply le_antisymm
  · rw [span_le]; rintro _ ⟨k, rfl⟩; exact smul_mem _ _ (subset_span ⟨k, rfl⟩)
  · rw [span_le]; rintro _ ⟨k, rfl⟩
    have : f k = r⁻¹ • (r • f k) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [this]; exact smul_mem _ _ (subset_span ⟨k, rfl⟩)

/- **組ごとの η 極限による補題7.33。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem group_limit {K ℓ : Fin a → ℕ} {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a) (nxt : Fin a → Fin a)
    (lc uo : ι → ℂ) (vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ (lc j ≠ lc u ∨ uo j ≠ uo u))}) ⊔
      span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    {κ3 κ5 : Type*} [Fintype κ3] [Fintype κ5] (t3i : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm5 : κ5 → ι → ι → ℂ)
    (h5 : ∀ k u j, j ≠ u → wm5 k u j ≠ 0 → blk j = blk u ∧ (lc j ≠ lc u ∨ uo j ≠ uo u))
    (lam5 : κ5 → ι → Fin a → ℂ) (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan0 : LinearMap.ker (PiQ P Q) ⊔ span ℂ (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k => lim0 lc uo vv y z (wm5 k))) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  set E := Fin a × Fin b × Fin c → ℂ
  set Kr := LinearMap.ker (PiQ (K := K) (ℓ := ℓ) P Q)
  let B := Module.finBasis ℂ Kr
  let T3v : κ3 → E := fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)
  let V : (Fin (finrank ℂ Kr) ⊕ κ3 ⊕ κ5) → Fin a × Fin b × Fin c → ℂ[X] :=
    Sum.elim (fun r ijk => C ((B r : E) ijk)) (Sum.elim (fun k ijk => C (T3v k ijk))
      (fun k ijk => ∑ uj : ι × ι, relTerm lc uo vv y z (wm5 k) uj ijk))
  -- 悪い η
  let Sbad : Finset ℂ := univ.image (fun p : ι × ι => (lc p.1 - lc p.2) / (uo p.2 - uo p.1))
  obtain ⟨η, hηS, hη0, hrk⟩ := exists_finrank_span_ge_of_limit V V (fun _ => 0) (fun _ _ => by simp) Sbad
  have hgood : ∀ u j, (lc j ≠ lc u ∨ uo j ≠ uo u) → lc j + η * uo j - (lc u + η * uo u) ≠ 0 := by
    intro u j hd he
    by_cases hu : uo j - uo u = 0
    · have : lc j = lc u := by linear_combination he - η * hu
      rcases hd with hd | hd
      · exact hd this
      · exact hd (sub_eq_zero.mp hu)
    · apply hηS
      refine mem_image.mpr ⟨(u, j), mem_univ _, ?_⟩
      field_simp
      linear_combination -he
  have hfac : ∀ p ∈ crossP lc, (facP lc uo p).eval η ≠ 0 := by
    intro p hp
    simp only [crossP, mem_filter] at hp
    have := hgood p.1 p.2 (Or.inl hp.2)
    simpa [facP, show lc p.2 + η * uo p.2 - (lc p.1 + η * uo p.1) =
      lc p.2 - lc p.1 + η * (uo p.2 - uo p.1) by ring] using this
  have hDη : (DP lc uo).eval η ≠ 0 := by
    rw [DP, eval_prod, prod_ne_zero_iff]; exact hfac
  -- 極限が張ること
  have hB : span ℂ (Set.range fun r => (B r : E)) = Kr := by
    have : Set.range (fun r => (B r : E)) = Kr.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hlim : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval 0) = ⊤ := by
    have hr : Set.range (fun k => fun ijk => (V k ijk).eval 0) =
        Set.range (fun r => (B r : E)) ∪ (Set.range T3v ∪
          Set.range (fun k => (DP lc uo).eval 0 • lim0 lc uo vv y z (wm5 k))) := by
      ext v; simp only [Set.mem_union, Set.mem_range]; constructor
      · rintro ⟨k, rfl⟩
        rcases k with r | k | k
        · exact Or.inl ⟨r, by funext ijk; simp [V]⟩
        · exact Or.inr (Or.inl ⟨k, by funext ijk; simp [V]⟩)
        · exact Or.inr (Or.inr ⟨k, by funext ijk; simp [V, relTerm_eval0]⟩)
      · rintro (⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨Sum.inl r, by funext ijk; simp [V]⟩
        · exact ⟨Sum.inr (Sum.inl k), by funext ijk; simp [V]⟩
        · exact ⟨Sum.inr (Sum.inr k), by funext ijk; simp [V, relTerm_eval0]⟩
    rw [hr, span_union, span_union, hB, span_range_smul _ (DP_eval0 lc uo), ← span_union]
    exact hspan0
  have hfull : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval η) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [hlim, finrank_top] at hrk
    exact hrk
  -- η での補題7.33
  refine lemma733_quotK (N := N) hN blk nxt (fun t => lc t + η * uo t) (fun t i => η * vv t i) y z P Q hQ hYg hZg
    (fun u => ?_) t3i u3 wm5 (fun k u j hju hw => ?_) lam5 γ5 β5 hrel ?_
  · rw [eq_top_iff, ← hF u]
    refine sup_le_sup_right (span_mono (Set.image_mono ?_)) _
    rintro j (rfl | ⟨hb, hd⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, sub_ne_zero.mp (hgood u j hd)⟩
  · obtain ⟨hb, hd⟩ := h5 k u j hju hw
    exact ⟨hb, sub_ne_zero.mp (hgood u j hd)⟩
  · rw [eq_top_iff, ← hfull, span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with r | k | k
    · apply mem_sup_left
      simp only [V, Sum.elim_inl, eval_C]
      exact (B r).2
    · apply mem_sup_right
      apply subset_span
      left; exact ⟨k, by funext ijk; simp [V, T3v]⟩
    · apply mem_sup_right
      show (fun ijk => (V (Sum.inr (Sum.inr k)) ijk).eval η) ∈ _
      have : (fun ijk => (V (Sum.inr (Sum.inr k)) ijk).eval η) =
          (-(DP lc uo).eval η) • (fun ijk => -∑ uj : ι × ι, pair1 (fun t => lc t + η * uo t)
            (fun t i => η * vv t i) y z (wm5 k) uj.1 uj.2 ijk) := by
        funext ijk
        simp only [V, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [relTerm_eval lc uo vv y z (wm5 k) η hη0 hfac]; ring
      rw [this]
      exact smul_mem _ _ (subset_span (Or.inr ⟨k, rfl⟩))

end RectangularH3.DuetU2
end

/- DuetU2.Receiver -/
section
/-!
# 第8.44節 受け手ごとの計算を同じ配置に戻す原則

第8章の配置（第8.36節）では、各点の組が一つの行き先 `dst` をもち、速度は `vv_t = vsc_t e_{dst t}`。
関係の列としては (54) の列 `J_u(w)`（`w ∈ ker F_i`、評価位置 `u`）だけを使い、(55) の列は数えない。
このとき `η → 0` の極限で各列は一つの成分 `dst u` にだけ台をもち、その成分の商での像は

  `(P_g Σ_j w_j (vsc_j - vsc_u)/(uo_j - uo_u) y_j) ⊗ (Q_g z_u)`（`j` は `u` と同じ組）

すなわち第8.37節の列族 (69) の元になる。通常列 `e_g ⊗ y_α ⊗ z_α` の像は `P_g y_α ⊗ Q_g z_α`。
従って「各受け手 `g` で、そこへ送る列と通常列の像が `C^{K_g} ⊗ C^{ℓ_g}` を張る」ことから `S_r` が従う
（`receiver_assembly`）。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- 成分の中の積 `β ⊗ γ`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tens {k l : ℕ} (β : Fin k → ℂ) (γ : Fin l → ℂ) : Fin k → Fin l → ℂ := fun i j => β i * γ j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem PiQ_t3 {K ℓ : Fin a → ℕ} (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ)
    (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ) (g' : Fin a) (β : Fin b → ℂ) (γ : Fin c → ℂ) (g : Fin a) :
    PiQ P Q (t3 g' β γ) g = if g = g' then tens ((P g).mulVec β) ((Q g).mulVec γ) else 0 := by
  funext k l
  simp only [PiQ, LinearMap.coe_mk, AddHom.coe_mk, t3, ev]
  by_cases h : g = g'
  · simp only [h, if_true, one_mul, tens, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  · simp [h]

/- 直和の各成分を、その成分だけに台をもつ列で張れば全体を張る。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem span_top_of_components {κ : Type*} {M : Fin a → Type*} [∀ g, AddCommGroup (M g)]
    [∀ g, Module ℂ (M g)] (F : κ → (g : Fin a) → M g) (cmp : κ → Fin a)
    (hsupp : ∀ k g, g ≠ cmp k → F k g = 0)
    (hcomp : ∀ g, span ℂ ((fun k => F k g) '' {k | cmp k = g}) = ⊤) :
    span ℂ (Set.range F) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  rw [← Finset.univ_sum_single x]
  refine sum_mem (fun g _ => ?_)
  have hx : x g ∈ span ℂ ((fun k => F k g) '' {k | cmp k = g}) := (hcomp g) ▸ mem_top
  have hle : span ℂ ((fun k => F k g) '' {k | cmp k = g}) ≤
      (span ℂ (Set.range F)).comap (LinearMap.single ℂ M g) := by
    rw [span_le]
    rintro _ ⟨k, hk, rfl⟩
    show Pi.single g (F k g) ∈ span ℂ (Set.range F)
    have : Pi.single g (F k g) = F k := by
      funext g'
      by_cases h : g' = g
      · subst h; simp
      · rw [Pi.single_eq_of_ne h, hsupp k g' (by rw [show cmp k = g from hk]; exact h)]
    rw [this]; exact subset_span ⟨k, rfl⟩
  exact hle hx

/- 列 `J_u(w)` の第二因子。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def jvec (lc uo vsc : ι → ℂ) (y : ι → Fin b → ℂ) (u : ι) (w : ι → ℂ) : Fin b → ℂ :=
  ∑ j, (if j ≠ u ∧ lc j = lc u then w j * ((vsc j - vsc u) / (uo j - uo u)) else 0) • y j

/- `w` について線形。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def jvecL (lc uo vsc : ι → ℂ) (y : ι → Fin b → ℂ) (u : ι) : (ι → ℂ) →ₗ[ℂ] (Fin b → ℂ) where
  toFun w := jvec lc uo vsc y u w
  map_add' w w' := by
    simp only [jvec, Pi.add_apply, ← sum_add_distrib, ← add_smul]
    exact sum_congr rfl (fun j _ => by split_ifs <;> simp [add_mul])
  map_smul' r w := by
    simp only [jvec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum, smul_smul]
    exact sum_congr rfl (fun j _ => by split_ifs <;> simp [mul_assoc])

/- `J_u(w)` の関係の係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def wmJ (u : ι) (w : ι → ℂ) : ι → ι → ℂ := fun u' j => if u' = u then w j else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lim0_wmJ (blk : ι → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a) (y : ι → Fin b → ℂ)
    (z : ι → Fin c → ℂ) (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    (u : ι) (w : ι → ℂ) (hw : ∀ j, w j ≠ 0 → blk j = blk u) :
    lim0 lc uo (fun t => vsc t • ev (dst t)) y z (wmJ u w) = t3 (dst u) (jvec lc uo vsc y u w) (z u) := by
  funext ijk
  simp only [lim0, wmJ, t3, jvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, sum_eq_single u (fun u' _ hu' => by simp [hu']) (by simp)]
  rw [sum_mul, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [if_true]
  by_cases h1 : j = u
  · simp [h1]
  · by_cases h2 : lc j = lc u
    · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, if_true, or_false, if_false, not_true_eq_false]
      by_cases hw0 : w j = 0
      · simp [hw0]
      · rw [hdst j u (hw j hw0) h2]; ring
    · simp [h1, h2]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem relOK_wmJ (blk : ι → Fin a) (nxt : Fin a → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (u : ι) (w : ι → ℂ) (hw : ∀ j, w j ≠ 0 → blk j = blk u)
    (cf : ι → ℂ) (hcf : ∀ t, cf t ≠ 0 → blk t = nxt (blk u))
    (hY : ∑ j, w j • y j = ∑ t, cf t • y t) :
    RelOK blk nxt y z 0 (fun t m => -(cf t * z u m)) 0 (wmJ u w) := by
  intro ijk
  obtain ⟨i, k, l⟩ := ijk
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, sub_zero, zero_sub]
  have h1 : ∑ uj : ι × ι, pair0 blk nxt y z (wmJ u w) uj.1 uj.2 (i, k, l) =
      ev (nxt (blk u)) i * ((∑ j, w j • y j) k * z u l) := by
    rw [Fintype.sum_prod_type, sum_eq_single u (fun u' _ hu' => by simp [pair0, wmJ, hu']) (by simp)]
    simp only [pair0, wmJ, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hw0 : w j = 0
    · simp [hw0]
    · rw [hw j hw0]; ring
  have h2 : ∑ j, ev (blk j) i * (y j k * -(cf j * z u l)) =
      -(ev (nxt (blk u)) i * ((∑ t, cf t • y t) k * z u l)) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl (fun t _ => ?_)
    by_cases hc : cf t = 0
    · simp [hc]
    · rw [hcf t hc]; ring
  rw [h1, h2, hY]; ring

/- **第8.44節の原則。** 各受け手で、送られる列 `J_u(w)` と通常列の商での像が全体を張れば `S_r`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem receiver_assembly {K ℓ : Fin a → ℕ} {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a)
    (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hdist : ∀ j u, j ≠ u → blk j = blk u → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    (hF : ∀ u, span ℂ (y '' {j | blk j = blk u}) ⊔ span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    (Wsp : ι → Submodule ℂ (ι → ℂ))
    (hWb : ∀ u, ∀ w ∈ Wsp u, ∀ j, w j ≠ 0 → blk j = blk u)
    (hWk : ∀ u, ∀ w ∈ Wsp u, ∑ j, w j • y j ∈ span ℂ (y '' {t | blk t = nxt (blk u)}))
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → ι) (g3 : κ3 → Fin a)
    (hcomp : ∀ g, span ℂ ({x | ∃ k, g3 k = g ∧ x = tens ((P g).mulVec (y (t3i k))) ((Q g).mulVec (z (t3i k)))} ∪
      {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u,
        x = tens ((P g).mulVec (jvec lc uo vsc y u w)) ((Q g).mulVec (z u))}) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let Bs := fun u => Module.finBasis ℂ (Wsp u)
  let κ5 := Σ u : ι, Fin (finrank ℂ (Wsp u))
  let wf : κ5 → ι → ℂ := fun k => (Bs k.1 k.2 : ι → ℂ)
  have hwf : ∀ k, wf k ∈ Wsp k.1 := fun k => (Bs k.1 k.2).2
  -- 関係の係数（右辺の展開）
  have hex : ∀ k : κ5, ∃ cf : ι → ℂ, (∀ t, cf t ≠ 0 → blk t = nxt (blk k.1)) ∧
      ∑ j, wf k j • y j = ∑ t, cf t • y t := by
    intro k
    have hm := hWk k.1 (wf k) (hwf k)
    rw [Fintype.mem_span_image_iff_exists_fun] at hm
    obtain ⟨c0, hc0⟩ := hm
    refine ⟨fun t => if h : blk t = nxt (blk k.1) then c0 ⟨t, h⟩ else 0, ?_, ?_⟩
    · intro t ht; by_contra h; exact ht (dif_neg h)
    · rw [← hc0]
      symm
      rw [← sum_filter_add_sum_filter_not univ (fun t => blk t = nxt (blk k.1))]
      rw [show ∑ t ∈ univ.filter (fun t => ¬ blk t = nxt (blk k.1)),
          (if h : blk t = nxt (blk k.1) then c0 ⟨t, h⟩ else 0) • y t = 0 from
        sum_eq_zero (fun t ht => by simp only [mem_filter] at ht; simp [ht.2]), add_zero]
      rw [Finset.sum_subtype (univ.filter fun t => blk t = nxt (blk k.1)) (p := fun t => blk t = nxt (blk k.1))
        (by simp)]
      exact sum_congr rfl (fun (t : {t // blk t = nxt (blk k.1)}) _ => by simp only [dif_pos t.2]; rfl)
  choose cf hcf1 hcf2 using hex
  refine group_limit (K := K) (ℓ := ℓ) hN blk nxt lc uo (fun t => vsc t • ev (dst t)) y z P Q hQ hYg hZg
    (fun u => ?_) t3i (fun k => ev (g3 k)) (fun k => wmJ k.1 (wf k)) (fun k u j hju hw => ?_)
    (fun _ => 0) (fun k t m => -(cf k t * z k.1 m)) (fun _ => 0)
    (fun k => relOK_wmJ blk nxt y z k.1 (wf k) (hWb k.1 _ (hwf k)) (cf k) (hcf1 k) (hcf2 k)) ?_
  · rw [eq_top_iff, ← hF u]
    refine sup_le_sup_right (span_mono (Set.image_mono ?_)) _
    intro j hj
    by_cases h : j = u
    · exact Or.inl h
    · exact Or.inr ⟨hj, hdist j u h hj⟩
  · simp only [wmJ] at hw
    split_ifs at hw with h
    · subst h
      have hb := hWb _ _ (hwf k) j hw
      exact ⟨hb, hdist j _ hju hb⟩
    · exact absurd rfl hw
  · -- 像が全体を張る
    apply span_top_of_quot (PiQ P Q) _ _ le_rfl
    let F : κ3 ⊕ κ5 → (g : Fin a) → Fin (K g) → Fin (ℓ g) → ℂ := Sum.elim
      (fun k => PiQ P Q (t3 (g3 k) (y (t3i k)) (z (t3i k))))
      (fun k => PiQ P Q (t3 (dst k.1) (jvec lc uo vsc y k.1 (wf k)) (z k.1)))
    have hT3 : ∀ k : κ3, (fun ijk : Fin a × Fin b × Fin c => ev (g3 k) ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) =
        t3 (g3 k) (y (t3i k)) (z (t3i k)) := fun k => rfl
    have hJ : ∀ k : κ5, lim0 lc uo (fun t => vsc t • ev (dst t)) y z (wmJ k.1 (wf k)) =
        t3 (dst k.1) (jvec lc uo vsc y k.1 (wf k)) (z k.1) :=
      fun k => lim0_wmJ blk lc uo vsc dst y z hdst k.1 (wf k) (hWb k.1 _ (hwf k))
    have himg : PiQ P Q '' (Set.range (fun k ijk => ev (g3 k) ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
        Set.range (fun k => lim0 lc uo (fun t => vsc t • ev (dst t)) y z (wmJ k.1 (wf k)))) = Set.range F := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.Sum.elim_range]
      congr 1
      funext k
      rcases k with k | k
      · rfl
      · show PiQ P Q (lim0 lc uo (fun t => vsc t • ev (dst t)) y z (wmJ k.1 (wf k))) = _
        rw [hJ]; rfl
    rw [himg]
    refine span_top_of_components F (Sum.elim g3 (fun k => dst k.1)) ?_ ?_
    · intro k g hg
      rcases k with k | k
      · simp only [F, Sum.elim_inl, PiQ_t3]; exact if_neg hg
      · simp only [F, Sum.elim_inr, PiQ_t3]; exact if_neg hg
    · intro g
      rw [eq_top_iff, ← hcomp g, span_le]
      rintro x (⟨k, hk, rfl⟩ | ⟨u, hu, w, hw, rfl⟩)
      · apply subset_span
        refine ⟨Sum.inl k, hk, ?_⟩
        simp only [F, Sum.elim_inl, PiQ_t3, hk, if_true]
      · -- `w` を基底で展開
        let L : (ι → ℂ) →ₗ[ℂ] (Fin (K g) → Fin (ℓ g) → ℂ) :=
          { toFun := fun w' => tens ((P g).mulVec (jvecL lc uo vsc y u w')) ((Q g).mulVec (z u))
            map_add' := fun w1 w2 => by
              funext i j; simp only [map_add, Matrix.mulVec_add, tens, Pi.add_apply]; ring
            map_smul' := fun r w1 => by
              funext i j; simp only [map_smul, Matrix.mulVec_smul, tens, Pi.smul_apply, smul_eq_mul,
                RingHom.id_apply]; ring }
        have hWsp : Wsp u = span ℂ (Set.range fun r => (Bs u r : ι → ℂ)) := by
          have : Set.range (fun r => (Bs u r : ι → ℂ)) = (Wsp u).subtype '' Set.range (Bs u) := by
            rw [← Set.range_comp]; rfl
          rw [this, ← Submodule.map_span, (Bs u).span_eq, Submodule.map_top, Submodule.range_subtype]
        have hmem : L w ∈ span ℂ (L '' Set.range fun r => (Bs u r : ι → ℂ)) := by
          rw [← Submodule.map_span, ← hWsp]; exact ⟨w, hw, rfl⟩
        refine span_mono ?_ hmem
        rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
        refine ⟨Sum.inr ⟨u, r⟩, hu, ?_⟩
        simp only [F, Sum.elim_inr, PiQ_t3, hu, if_true]
        rfl

end RectangularH3.DuetU2
end

/- U2Split171 -/
section
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def correction171 (lc uo:ι→ℂ) (v:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (p:ι×ι) (i:Fin a × Fin b × Fin c) : ℂ[X] :=
  if lc p.2=lc p.1 then 0 else
  C (w p.1 p.2 * ((v p.2 i.1-v p.1 i.1)*(y p.2 i.2.1*z p.1 i.2.2))) *
    ∏ t ∈ (crossP lc).erase p, facP lc uo t

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eval171 (lc uo:ι→ℂ) (v:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (η:ℂ)
    (same:∀u j,w u j≠0→lc j=lc u→v j=v u)
    (good:∀p∈crossP lc,(facP lc uo p).eval η≠0) (i:Fin a × Fin b × Fin c):
    (∑p:ι×ι,correction171 lc uo v y z w p i).eval η=
      (DP lc uo).eval η * ∑p:ι×ι,pair1 (fun t=>lc t+η*uo t) v y z w p.1 p.2 i:=by
  rw [eval_finsetSum,mul_sum]
  refine sum_congr rfl (fun p _=>?_)
  obtain ⟨u,j⟩:=p
  simp only [correction171,pair1]
  by_cases h:lc j=lc u
  · by_cases zero:w u j=0
    · simp [h,zero]
    simp [h,same u j zero h]
  have ne:j≠u:=fun e=>h (congrArg lc e)
  simp only [h,ne,if_false,eval_mul,eval_C]
  have mem:(u,j)∈crossP lc:=by simp [crossP,h]
  have d:(DP lc uo).eval η=(facP lc uo (u,j)).eval η*
      (∏ t ∈ (crossP lc).erase (u,j),facP lc uo t).eval η:=by
    rw [DP,←mul_prod_erase _ _ mem,eval_mul]
  have nz:=good _ mem
  have eq:(facP lc uo (u,j)).eval η=lc j+η*uo j-(lc u+η*uo u):=by simp [facP];ring
  rw [d,←eq]
  field_simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def affine171 (lc uo:ι→ℂ) (v vv:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (i:Fin a × Fin b × Fin c):ℂ[X]:=
  (∑p:ι×ι,relTerm lc uo vv y z w p i)+(∑p:ι×ι,correction171 lc uo v y z w p i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def limit171 (lc uo:ι→ℂ) (v vv:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (i:Fin a × Fin b × Fin c):ℂ:=
  lim0 lc uo vv y z w i+∑p:ι×ι,pair1 lc v y z w p.1 p.2 i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem zero171 (lc uo:ι→ℂ) (v vv:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ)
    (same:∀u j,w u j≠0→lc j=lc u→v j=v u) (i:Fin a × Fin b × Fin c):
    (affine171 lc uo v vv y z w i).eval 0=
      (DP lc uo).eval 0 * limit171 lc uo v vv y z w i:=by
  have good:∀p∈crossP lc,(facP lc uo p).eval 0≠0:=by
    intro p hp
    simp only [crossP,mem_filter] at hp
    simp [facP,sub_ne_zero.mpr hp.2]
  rw [affine171,eval_add,relTerm_eval0,eval171 _ _ _ _ _ _ _ same good,limit171,mul_add]
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lift171 (lc uo:ι→ℂ) (v vv:ι→Fin a→ℂ) (y:ι→Fin b→ℂ)
    (z:ι→Fin c→ℂ) (w:ι→ι→ℂ) (η:ℂ) (nz:η≠0)
    (same:∀u j,w u j≠0→lc j=lc u→v j=v u)
    (good:∀p∈crossP lc,(facP lc uo p).eval η≠0) (i:Fin a × Fin b × Fin c):
    (affine171 lc uo v vv y z w i).eval η=
      (DP lc uo).eval η * ∑p:ι×ι,pair1 (fun t=>lc t+η*uo t)
        (fun t g=>v t g+η*vv t g) y z w p.1 p.2 i:=by
  rw [affine171,eval_add,relTerm_eval _ _ _ _ _ _ η nz good,
    eval171 _ _ _ _ _ _ _ same good,←mul_add,←sum_add_distrib]
  apply congrArg ((DP lc uo).eval η * ·)
  refine sum_congr rfl (fun p _=>?_)
  unfold pair1
  split <;>ring

end
end RectangularH3.U2Jan
end

/- U2Split172 -/
section
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- GroupLimit.group_limit with velocities v + η vv, allowing
    exceptional points with a nonzero constant velocity in several directions. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem split172 {K ℓ : Fin a → ℕ} {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a) (nxt : Fin a → Fin a)
    (lc uo : ι → ℂ) (v vv : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (P : ∀ g, Matrix (Fin (K g)) (Fin b) ℂ) (Q : ∀ g, Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ : ∀ g, Function.Surjective (Q g).mulVec)
    (hYg : ∀ g y', (P g).mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hZg : ∀ g z', (Q g).mulVec z' = 0 →
      z' ∈ span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g}))
    (hF : ∀ u, span ℂ (y '' {j | j = u ∨ (blk j = blk u ∧ (lc j ≠ lc u ∨ uo j ≠ uo u))}) ⊔
      span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    {κ3 κ5 : Type*} [Fintype κ3] [Fintype κ5] (t3i : κ3 → ι) (u3 : κ3 → Fin a → ℂ)
    (wm5 : κ5 → ι → ι → ℂ)
    (same : ∀ k u j, wm5 k u j ≠ 0 → lc j = lc u → v j = v u)
    (h5 : ∀ k u j, j ≠ u → wm5 k u j ≠ 0 → blk j = blk u ∧ (lc j ≠ lc u ∨ uo j ≠ uo u))
    (lam5 : κ5 → ι → Fin a → ℂ) (γ5 : κ5 → ι → Fin c → ℂ) (β5 : κ5 → ι → Fin b → ℂ)
    (hrel : ∀ k, RelOK blk nxt y z (lam5 k) (γ5 k) (β5 k) (wm5 k))
    (hspan0 : LinearMap.ker (PiQ P Q) ⊔ span ℂ (Set.range (fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)) ∪
      Set.range (fun k => limit171 lc uo v vv y z (wm5 k))) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  set E := Fin a × Fin b × Fin c → ℂ
  set Kr := LinearMap.ker (PiQ (K := K) (ℓ := ℓ) P Q)
  let B := Module.finBasis ℂ Kr
  let T3v : κ3 → E := fun k ijk => u3 k ijk.1 * (y (t3i k) ijk.2.1 * z (t3i k) ijk.2.2)
  let V : (Fin (finrank ℂ Kr) ⊕ κ3 ⊕ κ5) → Fin a × Fin b × Fin c → ℂ[X] :=
    Sum.elim (fun r ijk => C ((B r : E) ijk)) (Sum.elim (fun k ijk => C (T3v k ijk))
      (fun k ijk => affine171 lc uo v vv y z (wm5 k) ijk))
  -- 悪い η
  let Sbad : Finset ℂ := univ.image (fun p : ι × ι => (lc p.1 - lc p.2) / (uo p.2 - uo p.1))
  obtain ⟨η, hηS, hη0, hrk⟩ := exists_finrank_span_ge_of_limit V V (fun _ => 0) (fun _ _ => by simp) Sbad
  have hgood : ∀ u j, (lc j ≠ lc u ∨ uo j ≠ uo u) → lc j + η * uo j - (lc u + η * uo u) ≠ 0 := by
    intro u j hd he
    by_cases hu : uo j - uo u = 0
    · have : lc j = lc u := by linear_combination he - η * hu
      rcases hd with hd | hd
      · exact hd this
      · exact hd (sub_eq_zero.mp hu)
    · apply hηS
      refine mem_image.mpr ⟨(u, j), mem_univ _, ?_⟩
      field_simp
      linear_combination -he
  have hfac : ∀ p ∈ crossP lc, (facP lc uo p).eval η ≠ 0 := by
    intro p hp
    simp only [crossP, mem_filter] at hp
    have := hgood p.1 p.2 (Or.inl hp.2)
    simpa [facP, show lc p.2 + η * uo p.2 - (lc p.1 + η * uo p.1) =
      lc p.2 - lc p.1 + η * (uo p.2 - uo p.1) by ring] using this
  have hDη : (DP lc uo).eval η ≠ 0 := by
    rw [DP, eval_prod, prod_ne_zero_iff]; exact hfac
  -- 極限が張ること
  have hB : span ℂ (Set.range fun r => (B r : E)) = Kr := by
    have : Set.range (fun r => (B r : E)) = Kr.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hlim : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval 0) = ⊤ := by
    have hr : Set.range (fun k => fun ijk => (V k ijk).eval 0) =
        Set.range (fun r => (B r : E)) ∪ (Set.range T3v ∪
          Set.range (fun k => (DP lc uo).eval 0 • limit171 lc uo v vv y z (wm5 k))) := by
      ext v; simp only [Set.mem_union, Set.mem_range]; constructor
      · rintro ⟨k, rfl⟩
        rcases k with r | k | k
        · exact Or.inl ⟨r, by funext ijk; simp [V]⟩
        · exact Or.inr (Or.inl ⟨k, by funext ijk; simp [V]⟩)
        · exact Or.inr (Or.inr ⟨k, by funext ijk; exact (zero171 lc uo v vv y z (wm5 k) (same k) ijk).symm⟩)
      · rintro (⟨r, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact ⟨Sum.inl r, by funext ijk; simp [V]⟩
        · exact ⟨Sum.inr (Sum.inl k), by funext ijk; simp [V]⟩
        · exact ⟨Sum.inr (Sum.inr k), by funext ijk; exact zero171 lc uo v vv y z (wm5 k) (same k) ijk⟩
    rw [hr, span_union, span_union, hB, span_range_smul _ (DP_eval0 lc uo), ← span_union]
    exact hspan0
  have hfull : span ℂ (Set.range fun k => fun ijk => (V k ijk).eval η) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [hlim, finrank_top] at hrk
    exact hrk
  -- η での補題7.33
  refine lemma733_quotK (N := N) hN blk nxt (fun t => lc t + η * uo t) (fun t i => v t i + η * vv t i) y z P Q hQ hYg hZg
    (fun u => ?_) t3i u3 wm5 (fun k u j hju hw => ?_) lam5 γ5 β5 hrel ?_
  · rw [eq_top_iff, ← hF u]
    refine sup_le_sup_right (span_mono (Set.image_mono ?_)) _
    rintro j (rfl | ⟨hb, hd⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, sub_ne_zero.mp (hgood u j hd)⟩
  · obtain ⟨hb, hd⟩ := h5 k u j hju hw
    exact ⟨hb, sub_ne_zero.mp (hgood u j hd)⟩
  · rw [eq_top_iff, ← hfull, span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with r | k | k
    · apply mem_sup_left
      simp only [V, Sum.elim_inl, eval_C]
      exact (B r).2
    · apply mem_sup_right
      apply subset_span
      left; exact ⟨k, by funext ijk; simp [V, T3v]⟩
    · apply mem_sup_right
      show (fun ijk => (V (Sum.inr (Sum.inr k)) ijk).eval η) ∈ _
      have : (fun ijk => (V (Sum.inr (Sum.inr k)) ijk).eval η) =
          (-(DP lc uo).eval η) • (fun ijk => -∑ uj : ι × ι, pair1 (fun t => lc t + η * uo t)
            (fun t i => v t i + η * vv t i) y z (wm5 k) uj.1 uj.2 ijk) := by
        funext ijk
        simp only [V, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [lift171 lc uo v vv y z (wm5 k) η hη0 (same k) hfac]; ring
      rw [this]
      exact smul_mem _ _ (subset_span (Or.inr ⟨k, rfl⟩))


end
end RectangularH3.U2Jan
end

/- U2Split173 -/
section
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def star173 (lc:ι→ℂ) (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) : Fin b→ℂ:=
  ∑j, (-(w j/(lc j-lc u))) • y j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem entry173 (blk:ι→Fin a) (lc uo vsc:ι→ℂ) (dst:ι→Fin a)
    (v:ι→Fin a→ℂ) (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ)
    (hdst:∀ j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (u:ι) (w:ι→ℂ) (hw:∀j,w j≠0→blk j=blk u) (off:∀j,w j≠0→v j=0):
    limit171 lc uo v (fun t=>vsc t • ev (dst t)) y z (wmJ u w)=
      t3 (dst u) (jvec lc uo vsc y u w) (z u)+
      fun i=>v u i.1*(star173 lc y u w i.2.1*z u i.2.2):=by
  funext i
  simp only [limit171,Pi.add_apply]
  rw [lim0_wmJ blk lc uo vsc dst y z hdst u w hw]
  apply congrArg (fun x : ℂ=>t3 (dst u) (jvec lc uo vsc y u w) (z u) i+x)
  rw [Fintype.sum_prod_type,sum_eq_single u]
  · unfold star173
    rw [Finset.sum_apply,sum_mul,mul_sum]
    refine sum_congr rfl (fun j _=>?_)
    by_cases e:j=u
    · simp [pair1,e]
    by_cases zero:w j=0
    · simp [pair1,wmJ,e,zero]
    simp only [pair1,wmJ,e,if_false,if_true,off j zero,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro u' _ h
    simp [pair1,wmJ,h]
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem zero173 (lc uo vsc:ι→ℂ) (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ)
    (star:∀j,w j≠0→lc j≠lc u):jvec lc uo vsc y u w=0:=by
  unfold jvec
  refine Finset.sum_eq_zero (fun j _=>?_)
  by_cases h:w j=0
  · simp [h]
  simp [star j h]

end
end RectangularH3.U2Jan
end

/- U2Split174 -/
section
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def route174 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) (g:Fin a):Fin b→ℂ:=
  ev (dst u) g • jvec lc uo vsc y u w + v u g • star173 lc y u w

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem on174 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) (g:Fin a)
    (normal:v u=0):route174 lc uo vsc dst v y u w g=
      if g=dst u then jvec lc uo vsc y u w else 0:=by
  by_cases e:g=dst u <;>simp [route174,ev,normal,e]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem special174 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) (g:Fin a)
    (star:∀j,w j≠0→lc j≠lc u):
    route174 lc uo vsc dst v y u w g=v u g • star173 lc y u w:=by
  rw [route174,zero173 _ _ _ _ _ _ star,smul_zero,zero_add]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem routePi174 {K ℓ:Fin a→ℕ} (blk:ι→Fin a) (lc uo vsc:ι→ℂ) (dst:ι→Fin a)
    (v:ι→Fin a→ℂ) (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ)
    (hdst:∀ j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (u:ι) (w:ι→ℂ) (hw:∀j,w j≠0→blk j=blk u) (off:∀j,w j≠0→v j=0)
    (P:∀g,Matrix (Fin (K g)) (Fin b) ℂ) (Q:∀g,Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (g:Fin a):
    PiQ P Q (limit171 lc uo v (fun t=>vsc t • ev (dst t)) y z (wmJ u w)) g=
      tens ((P g).mulVec (route174 lc uo vsc dst v y u w g)) ((Q g).mulVec (z u)):=by
  have eq:limit171 lc uo v (fun t=>vsc t • ev (dst t)) y z (wmJ u w)=
      fun i=>route174 lc uo vsc dst v y u w i.1 i.2.1*z u i.2.2:=by
    rw [entry173 blk lc uo vsc dst v y z hdst u w hw off]
    funext i
    simp only [Pi.add_apply,t3,route174,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  funext k l
  simp only [PiQ,LinearMap.coe_mk,AddHom.coe_mk,tens,Matrix.mulVec,dotProduct]
  rw [Fintype.sum_mul_sum]
  exact sum_congr rfl (fun _ _=>sum_congr rfl (fun _ _=>by ring))

end
end RectangularH3.U2Jan
end

/- U2Split175 -/
section
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem routed175 {K ℓ:Fin a→ℕ} (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ)
    (P:∀g,Matrix (Fin (K g)) (Fin b) ℂ) (Q:∀g,Matrix (Fin (ℓ g)) (Fin c) ℂ)
    (hQ:∀g,Function.Surjective (Q g).mulVec)
    (hYg:∀g y',(P g).mulVec y'=0→y'∈span ℂ (y '' {t|blk t=g}))
    (hZg:∀g z',(Q g).mulVec z'=0→z'∈span ℂ (z '' {t|blk t=g}) ⊔
      span ℂ (z '' {u|nxt (blk u)=g}))
    (hdist:∀j u,j≠u→blk j=blk u→(lc j≠lc u ∨ uo j≠uo u))
    (hdst:∀j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (hF:∀u,span ℂ (y '' {j|blk j=blk u}) ⊔ span ℂ (y '' {t|blk t=nxt (blk u)})=⊤)
    {κ:Type*} [Fintype κ] (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ)
    (inB:∀k j,w k j≠0→blk j=blk (pt k))
    (off:∀k j,w k j≠0→v j=0)
    (same:∀k j,w k j≠0→lc j=lc (pt k)→v (pt k)=0)
    (cross:∀k,∑ j,w k j • y j ∈ span ℂ (y '' {t|blk t=nxt (blk (pt k))}))
    (kill:∀k g,g≠toG k→(P g).mulVec (route174 lc uo vsc dst v y (pt k) (w k) g)=0)
    (full:∀g,span ℂ ({x|∃t,x=tens ((P g).mulVec (y t)) ((Q g).mulVec (z t))} ∪
      {x|∃k,toG k=g ∧ x=tens ((P g).mulVec (route174 lc uo vsc dst v y (pt k) (w k) g))
        ((Q g).mulVec (z (pt k)))})=⊤):
    ComplexSpanD a b c (Fintype.card ι):=by
  classical
  have ex:∀k,∃cf:ι→ℂ,(∀t,cf t≠0→blk t=nxt (blk (pt k))) ∧
      ∑j,w k j • y j=∑t,cf t • y t:=by
    intro k
    have hm:=cross k
    rw [Fintype.mem_span_image_iff_exists_fun] at hm
    obtain ⟨c0,hc0⟩:=hm
    refine ⟨fun t=>if h:blk t=nxt (blk (pt k)) then c0 ⟨t,h⟩ else 0,?_,?_⟩
    · intro t ht;by_contra h;exact ht (dif_neg h)
    rw [←hc0]
    symm
    rw [←sum_filter_add_sum_filter_not univ (fun t=>blk t=nxt (blk (pt k)))]
    rw [show ∑t∈univ.filter (fun t=>¬blk t=nxt (blk (pt k))),
        (if h:blk t=nxt (blk (pt k)) then c0 ⟨t,h⟩ else 0) • y t=0 from
      sum_eq_zero (fun t ht=>by simp only [mem_filter] at ht;simp [ht.2]),add_zero]
    rw [Finset.sum_subtype (univ.filter fun t=>blk t=nxt (blk (pt k)))
      (p:=fun t=>blk t=nxt (blk (pt k))) (by simp)]
    exact sum_congr rfl (fun (t:{t // blk t=nxt (blk (pt k))}) _=>by simp only [dif_pos t.2];rfl)
  choose cf bcf ecf using ex
  let vel:=fun t=>vsc t • ev (dst t)
  refine split172 (le_refl 2) blk nxt lc uo v vel y z P Q hQ hYg hZg (fun u=>?_)
    (Prod.fst:ι×Fin a→ι) (fun k=>ev k.2) (fun k=>wmJ (pt k) (w k)) ?_ ?_
    (fun _=>0) (fun k t m=> -(cf k t*z (pt k) m)) (fun _=>0)
    (fun k=>relOK_wmJ blk nxt y z (pt k) (w k) (inB k) (cf k) (bcf k) (ecf k)) ?_
  · rw [eq_top_iff,←hF u]
    refine sup_le_sup_right (span_mono (Set.image_mono ?_)) _
    intro j hj
    by_cases h:j=u
    · exact Or.inl h
    exact Or.inr ⟨hj,hdist j u h hj⟩
  · intro k u j hu eq
    unfold wmJ at hu
    split_ifs at hu with h
    · subst u
      exact (off k j hu).trans (same k j hu eq).symm
    exact (hu rfl).elim
  · intro k u j ne hu
    unfold wmJ at hu
    split_ifs at hu with h
    · subst u
      exact ⟨inB k j hu,hdist _ _ ne (inB k j hu)⟩
    exact (hu rfl).elim
  apply span_top_of_quot (PiQ P Q) _ _ le_rfl
  let F:(ι×Fin a) ⊕ κ→(g:Fin a)→Fin (K g)→Fin (ℓ g)→ℂ:=Sum.elim
    (fun k=>PiQ P Q (t3 k.2 (y k.1) (z k.1)))
    (fun k=>PiQ P Q (limit171 lc uo v vel y z (wmJ (pt k) (w k))))
  rw [Set.image_union,←Set.range_comp,←Set.range_comp,←Set.Sum.elim_range]
  change span ℂ (Set.range F)=⊤
  have eq (k:κ) (g:Fin a):F (.inr k) g=
      tens ((P g).mulVec (route174 lc uo vsc dst v y (pt k) (w k) g)) ((Q g).mulVec (z (pt k))):=
    routePi174 blk lc uo vsc dst v y z hdst (pt k) (w k) (inB k) (off k) P Q g
  refine span_top_of_components F (Sum.elim Prod.snd toG) ?_ ?_
  · intro k g hg
    rcases k with k|k
    · exact (PiQ_t3 P Q _ _ _ _).trans (if_neg hg)
    rw [eq,kill k g hg]
    funext i j
    simp [tens]
  intro g
  rw [eq_top_iff,←full g,span_le]
  rintro x (⟨t,rfl⟩|⟨k,h,rfl⟩)
  · apply subset_span
    refine ⟨.inl (t,g),rfl,?_⟩
    simp only [F,Sum.elim_inl,PiQ_t3,if_true]
  apply subset_span
  exact ⟨.inr k,h,eq k g⟩

end
end RectangularH3.U2Jan
end

/- DuetU2.ReceiverYZ -/
section
/-!
# 受け手ごとの条件を第二・第三ベクトルだけで述べる

`receiver_assembly` の商写像 `P_g, Q_g` を、点の第二・第三ベクトルから作る：
`P_g` は `span {y_t : blk t = g}` による商、`Q_g` は `span {z_t : blk t = g} ⊔ span {z_u : nxt (blk u) = g}`
による商（座標は商空間の基底）。すると受け手 `g` の条件は `C^b ⊗ C^c` の中で

  `{y_t ⊗ γ} ∪ {β ⊗ z_t} ∪ {通常列 y_α ⊗ z_α} ∪ {J の列 jvec ⊗ z_u}` が全体を張る

ことと同じになる（`receiver_yz`）。こうして全ての条件が、点のデータを成分とする行列の階数条件になり、
`exists_point_of_genericRankGE` で同時に課せる形になる。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule


/- 部分空間による商の座標行列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def quotMat {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    Matrix (Fin (finrank ℂ ((Fin n → ℂ) ⧸ U))) (Fin n) ℂ :=
  LinearMap.toMatrix' ((Module.finBasis ℂ ((Fin n → ℂ) ⧸ U)).equivFun.toLinearMap ∘ₗ U.mkQ)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem quotMat_mulVec {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ) :
    (quotMat U).mulVec v = (Module.finBasis ℂ ((Fin n → ℂ) ⧸ U)).equivFun (U.mkQ v) := by
  rw [quotMat, LinearMap.toMatrix'_mulVec]; rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem quotMat_mulVec_eq_zero {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ) :
    (quotMat U).mulVec v = 0 ↔ v ∈ U := by
  rw [quotMat_mulVec, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem quotMat_surjective {n : ℕ} (U : Submodule ℂ (Fin n → ℂ)) :
    Function.Surjective (quotMat U).mulVec := by
  intro x
  obtain ⟨q, rfl⟩ := (Module.finBasis ℂ ((Fin n → ℂ) ⧸ U)).equivFun.surjective x
  obtain ⟨v, rfl⟩ := U.mkQ_surjective q
  exact ⟨v, quotMat_mulVec U v⟩

/- 一成分の商写像 `M ↦ P M Qᵀ`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def PQ {k l b c : ℕ} (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ) :
    (Fin b → Fin c → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) where
  toFun M i j := ∑ x, ∑ y, P i x * Q j y * M x y
  map_add' _ _ := by funext i j; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    funext i j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem PQ_tens {k l b c : ℕ} (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ)
    (β : Fin b → ℂ) (γ : Fin c → ℂ) : PQ P Q (tens β γ) = tens (P.mulVec β) (Q.mulVec γ) := by
  funext i j
  simp only [PQ, LinearMap.coe_mk, AddHom.coe_mk, tens, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_mul_sum]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem PQ_surjective {k l b c : ℕ} (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ)
    (hP : Function.Surjective P.mulVec) (hQ : Function.Surjective Q.mulVec) :
    Function.Surjective (PQ P Q) := by
  intro X
  choose pv hpv using fun i : Fin k => hP (eu i)
  choose qv hqv using fun j : Fin l => hQ (eu j)
  refine ⟨∑ i, ∑ j, X i j • tens (pv i) (qv j), ?_⟩
  rw [map_sum]
  simp only [map_sum, map_smul, PQ_tens, hpv, hqv]
  funext i' j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tens, eu]
  rw [sum_eq_single i' (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
  rw [sum_eq_single j' (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem tens_zero_left {k l : ℕ} (γ : Fin l → ℂ) : tens (0 : Fin k → ℂ) γ = 0 := by
  funext i j; simp [tens]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem tens_zero_right {k l : ℕ} (β : Fin k → ℂ) : tens β (0 : Fin l → ℂ) = 0 := by
  funext i j; simp [tens]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- **受け手ごとの条件（第二・第三ベクトルだけで述べた版）。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem receiver_yz {N : ℕ} (hN : 2 ≤ N) (blk : ι → Fin a)
    (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (hdist : ∀ j u, j ≠ u → blk j = blk u → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    (hF : ∀ u, span ℂ (y '' {j | blk j = blk u}) ⊔ span ℂ (y '' {t | blk t = nxt (blk u)}) = ⊤)
    (Wsp : ι → Submodule ℂ (ι → ℂ))
    (hWb : ∀ u, ∀ w ∈ Wsp u, ∀ j, w j ≠ 0 → blk j = blk u)
    (hWk : ∀ u, ∀ w ∈ Wsp u, ∑ j, w j • y j ∈ span ℂ (y '' {t | blk t = nxt (blk u)}))
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → ι) (g3 : κ3 → Fin a)
    (hcomp : ∀ g, span ℂ ({x | ∃ t, blk t = g ∧ ∃ γ, x = tens (y t) γ} ∪
      {x | ∃ t, (blk t = g ∨ nxt (blk t) = g) ∧ ∃ β, x = tens β (z t)} ∪
      {x | ∃ k, g3 k = g ∧ x = tens (y (t3i k)) (z (t3i k))} ∪
      {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (jvec lc uo vsc y u w) (z u)}) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let UY : Fin a → Submodule ℂ (Fin b → ℂ) := fun g => span ℂ (y '' {t | blk t = g})
  let UZ : Fin a → Submodule ℂ (Fin c → ℂ) := fun g =>
    span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g})
  refine receiver_assembly (K := fun g => finrank ℂ ((Fin b → ℂ) ⧸ UY g))
    (ℓ := fun g => finrank ℂ ((Fin c → ℂ) ⧸ UZ g)) hN blk nxt lc uo vsc dst y z
    (fun g => quotMat (UY g)) (fun g => quotMat (UZ g)) (fun g => quotMat_surjective _)
    (fun g y' h => (quotMat_mulVec_eq_zero _ _).mp h) (fun g z' h => (quotMat_mulVec_eq_zero _ _).mp h)
    hdist hdst hF Wsp hWb hWk t3i g3 (fun g => ?_)
  set L := PQ (quotMat (UY g)) (quotMat (UZ g))
  have hL : Function.Surjective L := PQ_surjective _ _ (quotMat_surjective _) (quotMat_surjective _)
  have hmap := congrArg (Submodule.map L) (hcomp g)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr hL, Submodule.map_span] at hmap
  rw [eq_top_iff, ← hmap, span_le]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ((⟨t, ht, γ, rfl⟩ | ⟨t, ht, β, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨u, hu, w, hw, rfl⟩
  · have : (quotMat (UY g)).mulVec (y t) = 0 :=
      (quotMat_mulVec_eq_zero _ _).mpr (subset_span ⟨t, ht, rfl⟩)
    simp only [L, PQ_tens, this, tens_zero_left]; exact zero_mem _
  · have : (quotMat (UZ g)).mulVec (z t) = 0 := by
      rw [quotMat_mulVec_eq_zero]
      rcases ht with ht | ht
      · exact mem_sup_left (subset_span ⟨t, ht, rfl⟩)
      · exact mem_sup_right (subset_span ⟨t, ht, rfl⟩)
    simp only [L, PQ_tens, this, tens_zero_right]; exact zero_mem _
  · simp only [L, PQ_tens]
    exact subset_span (Or.inl ⟨k, hk, rfl⟩)
  · simp only [L, PQ_tens]
    exact subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)

end RectangularH3.DuetU2
end

/- DuetU2.GenericReceiver -/
section
/-!
# 受け手ごとの条件を一般の点で同時に課す

論文の第8.44節：「成分ごとに証明した小行列式の非消滅を同時選択で課す」。点の第二・第三ベクトルを
多変数多項式 `yP, zP`（変数 `σ`）で与える。`ker F_i` に入れたい係数 `w ∈ Wsp u` については、
`Σ_j w_j yP_j = Σ_t cf_t yP_t`（`t` は次の番号）が多項式として恒等的に成り立つとする（パラメータ表示で
核の形を課す）。このとき

* 各 `u` について `F_i` の全射性（`hF`）がどこか一点で成り立ち、
* 各受け手 `g` について受け手の条件（`receiver_yz` の `hcomp`）がどこか一点で成り立てば、

全ての条件が共通の一点で同時に成り立ち、`S_r`（`ComplexSpanD`）が従う（`receiver_generic`）。
各受け手で別々の特殊化（標準基底の選択など）を使ってよい、という論文の手続きの形式化である。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule


variable {σ : Type*}

/- 有限個の「列が全体を張る」条件は、それぞれ一点で成り立てば共通の一点で同時に成り立つ。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_common_span_top {R κ ιc : Type*} [Fintype R] [Fintype κ] (s : Finset ιc)
    (F : ιc → κ → R → MvPolynomial σ ℂ)
    (h : ∀ i ∈ s, ∃ x : σ → ℂ, span ℂ (Set.range fun k r => MvPolynomial.eval x (F i k r)) = ⊤) :
    ∃ x : σ → ℂ, ∀ i ∈ s, span ℂ (Set.range fun k r => MvPolynomial.eval x (F i k r)) = ⊤ := by
  classical
  let M : ∀ _ : ιc, Matrix R κ (MvPolynomial σ ℂ) := fun i => Matrix.of fun r k => F i k r
  have hcol : ∀ i (x : σ → ℂ), ((M i).map (MvPolynomial.eval x)).rank =
      finrank ℂ (span ℂ (Set.range fun k r => MvPolynomial.eval x (F i k r))) := by
    intro i x; rw [Matrix.rank_eq_finrank_span_cols]; congr 2
  have hfull : ∀ (S : Submodule ℂ (R → ℂ)), S = ⊤ ↔ Fintype.card R ≤ finrank ℂ S := by
    intro S; constructor
    · rintro rfl; rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    · intro hS; apply Submodule.eq_top_of_finrank_eq; apply le_antisymm (Submodule.finrank_le _)
      rwa [Module.finrank_fintype_fun_eq_card]
  have hg : ∀ i ∈ s, GenericRankGE (M i) (Fintype.card R) := by
    intro i hi; obtain ⟨x, hx⟩ := h i hi
    exact genericRankGE_of_point (M i) x (by rw [hcol]; exact (hfull _).mp hx)
  obtain ⟨x, hx⟩ := exists_point_of_genericRankGE s M (fun _ => Fintype.card R) hg
  exact ⟨x, fun i hi => (hfull _).mpr (by rw [← hcol]; exact hx i hi)⟩

/- 行列と一列の並びの同型。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def curryE (b c : ℕ) : (Fin b × Fin c → ℂ) ≃ₗ[ℂ] (Fin b → Fin c → ℂ) where
  toFun v j m := v (j, m)
  invFun M r := M r.1 r.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/- 一列の並びと行列の形で、全体を張る条件は同じ。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem span_curry_top {κ : Type*} {b c : ℕ} (G : κ → Fin b × Fin c → ℂ) :
    span ℂ (Set.range G) = ⊤ ↔ span ℂ (Set.range fun k (j : Fin b) (m : Fin c) => G k (j, m)) = ⊤ := by
  have hr : (Set.range fun k (j : Fin b) (m : Fin c) => G k (j, m)) = (curryE b c).toLinearMap '' Set.range G := by
    rw [← Set.range_comp]; rfl
  rw [hr, ← Submodule.map_span]
  exact (Submodule.map_eq_top_iff (e := curryE b c)).symm

/- `tens` の第一因子についての線形写像。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tensL1 {k l : ℕ} (γ : Fin l → ℂ) : (Fin k → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) where
  toFun β := tens β γ
  map_add' _ _ := by funext i j; simp [tens, add_mul]
  map_smul' _ _ := by funext i j; simp [tens, mul_assoc]

/- `tens` の第二因子についての線形写像。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tensL2 {k l : ℕ} (β : Fin k → ℂ) : (Fin l → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) where
  toFun γ := tens β γ
  map_add' _ _ := by funext i j; simp [tens, mul_add]
  map_smul' _ _ := by funext i j; simp [tens]; ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tens_mem_of_right {k l : ℕ} (S : Submodule ℂ (Fin k → Fin l → ℂ)) (β : Fin k → ℂ)
    (h : ∀ m, tens β (eu m) ∈ S) (γ : Fin l → ℂ) : tens β γ ∈ S := by
  have : tens β γ = tensL2 β γ := rfl
  rw [this, vec_eq_sum_eu γ, map_sum]
  exact sum_mem (fun m _ => by rw [map_smul]; exact smul_mem _ _ (h m))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tens_mem_of_left {k l : ℕ} (S : Submodule ℂ (Fin k → Fin l → ℂ)) (γ : Fin l → ℂ)
    (h : ∀ j, tens (eu j) γ ∈ S) (β : Fin k → ℂ) : tens β γ ∈ S := by
  have : tens β γ = tensL1 γ β := rfl
  rw [this, vec_eq_sum_eu β, map_sum]
  exact sum_mem (fun m _ => by rw [map_smul]; exact smul_mem _ _ (h m))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem span_tens_top {k l : ℕ} : span ℂ {x : Fin k → Fin l → ℂ | ∃ β γ, x = tens β γ} = ⊤ := by
  rw [eq_top_iff]
  intro M _
  have : M = ∑ j, ∑ m, M j m • tens (eu j) (eu m) := by
    funext j' m'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tens, eu]
    rw [sum_eq_single j' (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    rw [sum_eq_single m' (fun m _ hm => by simp [Ne.symm hm]) (by simp)]
    simp
  rw [this]
  exact sum_mem (fun j _ => sum_mem (fun m _ => smul_mem _ _ (subset_span ⟨_, _, rfl⟩)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- 評価。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def evV {n : ℕ} (x : σ → ℂ) (v : Fin n → MvPolynomial σ ℂ) : Fin n → ℂ :=
  fun i => MvPolynomial.eval x (v i)

/- 受け手 `g` の条件の集合（`receiver_yz` の `hcomp` と同じ）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def recvSet (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*}
    (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a) : Set (Fin b → Fin c → ℂ) :=
  {x | ∃ t, blk t = g ∧ ∃ γ, x = tens (y t) γ} ∪
    {x | ∃ t, (blk t = g ∨ nxt (blk t) = g) ∧ ∃ β, x = tens β (z t)} ∪
    {x | ∃ k, g3 k = g ∧ x = tens (y (t3i k)) (z (t3i k))} ∪
    {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (jvec lc uo vsc y u w) (z u)}

/- 多項式の `jvec`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def jvecP (lc uo vsc : ι → ℂ) (yP : ι → Fin b → MvPolynomial σ ℂ) (u : ι) (w : ι → ℂ) :
    Fin b → MvPolynomial σ ℂ := fun i =>
  ∑ j, MvPolynomial.C (if j ≠ u ∧ lc j = lc u then w j * ((vsc j - vsc u) / (uo j - uo u)) else 0) * yP j i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem evV_jvecP (x : σ → ℂ) (lc uo vsc : ι → ℂ) (yP : ι → Fin b → MvPolynomial σ ℂ) (u : ι)
    (w : ι → ℂ) : evV x (jvecP lc uo vsc yP u w) = jvec lc uo vsc (fun t => evV x (yP t)) u w := by
  funext i
  simp only [evV, jvecP, jvec, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_apply]
  refine sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp [smul_eq_mul, evV]

/- 多項式の積。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def tensP {k l : ℕ} (β : Fin k → MvPolynomial σ ℂ) (γ : Fin l → MvPolynomial σ ℂ)
    (r : Fin k × Fin l) : MvPolynomial σ ℂ := β r.1 * γ r.2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eval_tensP {k l : ℕ} (x : σ → ℂ) (β : Fin k → MvPolynomial σ ℂ) (γ : Fin l → MvPolynomial σ ℂ)
    (r : Fin k × Fin l) : MvPolynomial.eval x (tensP β γ r) = tens (evV x β) (evV x γ) r.1 r.2 := by
  simp [tensP, tens, evV]

/- 多項式の単位ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def euP {n : ℕ} (m : Fin n) : Fin n → MvPolynomial σ ℂ := fun i => MvPolynomial.C (eu m i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem evV_euP {n : ℕ} (x : σ → ℂ) (m : Fin n) : evV x (euP (σ := σ) m) = eu m := by
  funext i; simp [evV, euP]

/- 列の添字。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev RCol (ι κ3 : Type*) (Wsp : ι → Submodule ℂ (ι → ℂ)) :=
  (ι × Fin c) ⊕ (ι × Fin b) ⊕ κ3 ⊕ (Σ u : ι, Fin (finrank ℂ (Wsp u)))

/- 受け手 `g` の多項式の列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def recvColP (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a) :
    RCol (b := b) (c := c) ι κ3 Wsp → Fin b × Fin c → MvPolynomial σ ℂ :=
  Sum.elim (fun tm => if blk tm.1 = g then tensP (yP tm.1) (euP tm.2) else 0)
    (Sum.elim (fun tj => if blk tj.1 = g ∨ nxt (blk tj.1) = g then tensP (euP tj.2) (zP tj.1) else 0)
    (Sum.elim (fun k => if g3 k = g then tensP (yP (t3i k)) (zP (t3i k)) else 0)
      (fun ur => if dst ur.1 = g then
        tensP (jvecP lc uo vsc yP ur.1 (Module.finBasis ℂ (Wsp ur.1) ur.2 : ι → ℂ)) (zP ur.1) else 0)))

/- `F_i` の全射の条件の多項式の列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def fColP (blk : ι → Fin a) (nxt : Fin a → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ)
    (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*} (u : ι) :
    RCol (b := b) (c := c) ι κ3 Wsp → Fin b × Fin c → MvPolynomial σ ℂ :=
  Sum.elim (fun tm => if blk tm.1 = blk u ∨ blk tm.1 = nxt (blk u) then tensP (yP tm.1) (euP tm.2) else 0)
    (fun _ => 0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem recvColP_span (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (x : σ → ℂ) :
    span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g k (j, m))) =
    span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) Wsp t3i g3 g) := by
  classical
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with ⟨t, m⟩ | ⟨t, j⟩ | k | ⟨u, r⟩
    · by_cases h : blk t = g
      · apply subset_span; left; left; left
        exact ⟨t, h, eu m, by funext j' m'; simp [recvColP, h, eval_tensP, evV_euP]⟩
      · have : (fun (j : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g (Sum.inl (t, m)) (j, m'))) = 0 := by
          funext j' m'; simp [recvColP, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : blk t = g ∨ nxt (blk t) = g
      · apply subset_span; left; left; right
        exact ⟨t, h, eu j, by funext j' m'; simp [recvColP, h, eval_tensP, evV_euP]⟩
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g
              (Sum.inr (Sum.inl (t, j))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColP, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : g3 k = g
      · apply subset_span; left; right
        exact ⟨k, h, by funext j' m'; simp [recvColP, h, eval_tensP]⟩
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g
              (Sum.inr (Sum.inr (Sum.inl k))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColP, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : dst u = g
      · apply subset_span; right
        refine ⟨u, h, (Module.finBasis ℂ (Wsp u) r : ι → ℂ), (Module.finBasis ℂ (Wsp u) r).2, ?_⟩
        funext j' m'; simp only [recvColP, Sum.elim_inr, h, if_true, eval_tensP, evV_jvecP]
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g
              (Sum.inr (Sum.inr (Sum.inr ⟨u, r⟩))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColP, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
  · rw [span_le]
    set S := span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g k (j, m)))
    rintro _ (((⟨t, ht, γ, rfl⟩ | ⟨t, ht, β, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨u, hu, w, hw, rfl⟩)
    · refine tens_mem_of_right S _ (fun m => subset_span ⟨Sum.inl (t, m), ?_⟩) γ
      funext j' m'; simp [recvColP, ht, eval_tensP, evV_euP]
    · refine tens_mem_of_left S _ (fun j => subset_span ⟨Sum.inr (Sum.inl (t, j)), ?_⟩) β
      funext j' m'; simp [recvColP, ht, eval_tensP, evV_euP]
    · exact subset_span ⟨Sum.inr (Sum.inr (Sum.inl k)), by funext j' m'; simp [recvColP, hk, eval_tensP]⟩
    · set Bs := Module.finBasis ℂ (Wsp u)
      have hwe : w = ∑ r, Bs.repr ⟨w, hw⟩ r • (Bs r : ι → ℂ) := by
        have := congrArg Subtype.val (Bs.sum_repr ⟨w, hw⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        exact this.symm
      have : tens (jvec lc uo vsc (fun t => evV x (yP t)) u w) (evV x (zP u)) =
          tensL1 (evV x (zP u)) (jvecL lc uo vsc (fun t => evV x (yP t)) u w) := rfl
      rw [this, hwe, map_sum, map_sum]
      refine sum_mem (fun r _ => ?_)
      rw [map_smul, map_smul]
      refine smul_mem _ _ (subset_span ⟨Sum.inr (Sum.inr (Sum.inr ⟨u, r⟩)), ?_⟩)
      funext j' m'
      simp only [recvColP, Sum.elim_inr, hu, if_true, eval_tensP, evV_jvecP]; rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fColP_span (hc : 0 < c) (blk : ι → Fin a) (nxt : Fin a → Fin a)
    (yP : ι → Fin b → MvPolynomial σ ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ)) {κ3 : Type*} (u : ι)
    (x : σ → ℂ) :
    span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u k (j, m))) = ⊤ ↔
    span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
      span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤ := by
  classical
  set y := fun t => evV x (yP t)
  set S := span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u k (j, m)))
  have hU : span ℂ (y '' {j | blk j = blk u}) ⊔ span ℂ (y '' {t | blk t = nxt (blk u)}) =
      span ℂ (y '' {t | blk t = blk u ∨ blk t = nxt (blk u)}) := by
    rw [← span_union, ← Set.image_union]; rfl
  rw [hU]
  constructor
  · intro h
    rw [eq_top_iff]
    intro β _
    have hβ : tens β (eu ⟨0, hc⟩) ∈ S := h ▸ mem_top
    let col0 : (Fin b → Fin c → ℂ) →ₗ[ℂ] (Fin b → ℂ) :=
      { toFun := fun M j => M j ⟨0, hc⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hle : S ≤ (span ℂ (y '' {t | blk t = blk u ∨ blk t = nxt (blk u)})).comap col0 := by
      rw [span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rcases k with ⟨t, m⟩ | k
      · by_cases h1 : blk t = blk u ∨ blk t = nxt (blk u)
        · by_cases hm : (⟨0, hc⟩ : Fin c) = m
          · have : col0 (fun (j : Fin b) (m' : Fin c) =>
                MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u (Sum.inl (t, m)) (j, m'))) = y t := by
              funext j; simp [col0, fColP, h1, eval_tensP, evV_euP, tens, eu, hm, y]
            rw [this]; exact subset_span ⟨t, h1, rfl⟩
          · have : col0 (fun (j : Fin b) (m' : Fin c) =>
                MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u (Sum.inl (t, m)) (j, m'))) = 0 := by
              funext j; simp [col0, fColP, h1, eval_tensP, evV_euP, tens, eu, hm]
            rw [this]; exact zero_mem _
        · have : col0 (fun (j : Fin b) (m' : Fin c) =>
              MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u (Sum.inl (t, m)) (j, m'))) = 0 := by
            funext j; simp [col0, fColP, h1]
          rw [this]; exact zero_mem _
      · have : col0 (fun (j : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u (Sum.inr k) (j, m'))) = 0 := by
          funext j; simp [col0, fColP]
        rw [this]; exact zero_mem _
    have := hle hβ
    simpa [col0, tens, eu] using this
  · intro h
    rw [eq_top_iff, ← span_tens_top, span_le]
    rintro _ ⟨β, γ, rfl⟩
    have hβ : β ∈ span ℂ (y '' {t | blk t = blk u ∨ blk t = nxt (blk u)}) := h ▸ mem_top
    refine tens_mem_of_right _ β (fun m => ?_) γ
    have hle : span ℂ (y '' {t | blk t = blk u ∨ blk t = nxt (blk u)}) ≤ S.comap (tensL1 (eu m)) := by
      rw [span_le]
      rintro _ ⟨t, ht, rfl⟩
      change blk t = blk u ∨ blk t = nxt (blk u) at ht
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      exact subset_span ⟨Sum.inl (t, m), by
        funext j' m'; simp [fColP, ht, eval_tensP, evV_euP, y, tensL1]⟩
    exact hle hβ

/- **受け手ごとの条件を一般の点で同時に課す。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem receiver_generic {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) (blk : ι → Fin a)
    (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    (hdist : ∀ j u, j ≠ u → blk j = blk u → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    (Wsp : ι → Submodule ℂ (ι → ℂ))
    (hWb : ∀ u, ∀ w ∈ Wsp u, ∀ j, w j ≠ 0 → blk j = blk u)
    (hWk : ∀ u, ∀ w ∈ Wsp u, ∃ cf : ι → MvPolynomial σ ℂ, (∀ t, cf t ≠ 0 → blk t = nxt (blk u)) ∧
      ∀ i, ∑ j, MvPolynomial.C (w j) * yP j i = ∑ t, cf t * yP t i)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → ι) (g3 : κ3 → Fin a)
    (hFpt : ∀ u, ∃ x : σ → ℂ, span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
      span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤)
    (hcpt : ∀ g, ∃ x : σ → ℂ, span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t))
      (fun t => evV x (zP t)) Wsp t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let FP : (ι ⊕ Fin a) → RCol (b := b) (c := c) ι κ3 Wsp → Fin b × Fin c → MvPolynomial σ ℂ :=
    Sum.elim (fun u => fColP (κ3 := κ3) blk nxt yP Wsp u)
      (fun g => recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g)
  have hu : ∀ u x, span ℂ (Set.range fun k r => MvPolynomial.eval x (FP (Sum.inl u) k r)) = ⊤ ↔
      span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
        span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤ := fun u x =>
    (span_curry_top (fun k r => MvPolynomial.eval x (fColP (κ3 := κ3) blk nxt yP Wsp u k r))).trans
      (fColP_span hc blk nxt yP Wsp u x)
  have hg : ∀ g x, span ℂ (Set.range fun k r => MvPolynomial.eval x (FP (Sum.inr g) k r)) = ⊤ ↔
      span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) Wsp t3i g3 g) = ⊤ :=
    fun g x => by
      have h1 := span_curry_top (fun k r => MvPolynomial.eval x (recvColP blk nxt lc uo vsc dst yP zP Wsp t3i g3 g k r))
      rw [recvColP_span blk nxt lc uo vsc dst yP zP Wsp t3i g3 g x] at h1
      exact h1
  obtain ⟨x, hx⟩ := exists_common_span_top univ FP (fun i _ => by
    rcases i with u | g
    · obtain ⟨x, hx⟩ := hFpt u
      exact ⟨x, (hu u x).mpr hx⟩
    · obtain ⟨x, hx⟩ := hcpt g
      exact ⟨x, (hg g x).mpr hx⟩)
  refine receiver_yz hN blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) hdist hdst
    (fun u => (hu u x).mp (hx (Sum.inl u) (mem_univ _)))
    Wsp hWb (fun u w hw => ?_) t3i g3 (fun g => (hg g x).mp (hx (Sum.inr g) (mem_univ _)))
  obtain ⟨cf, hcf1, hcf2⟩ := hWk u w hw
  have : ∑ j, w j • evV x (yP j) = ∑ t, MvPolynomial.eval x (cf t) • evV x (yP t) := by
    funext i
    have := congrArg (MvPolynomial.eval x) (hcf2 i)
    simpa [evV, Finset.sum_apply, map_sum] using this
  rw [this]
  refine sum_mem (fun t _ => ?_)
  by_cases h : cf t = 0
  · simp [h]
  · exact smul_mem _ _ (subset_span ⟨t, hcf1 t h, rfl⟩)

end RectangularH3.DuetU2
end

/- U2Split176 -/
section
open Finset Polynomial Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def family176 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ) {κ:Type*} (pt:κ→ι) (toG:κ→Fin a)
    (w:κ→ι→ℂ) (g:Fin a):Set (Fin b→Fin c→ℂ):=
  {x|∃t,blk t=g ∧ ∃γ,x=tens (y t) γ} ∪
  {x|∃t,(blk t=g ∨ nxt (blk t)=g) ∧ ∃β,x=tens β (z t)} ∪
  {x|∃t,x=tens (y t) (z t)} ∪
  {x|∃k,toG k=g ∧ x=tens (route174 lc uo vsc dst v y (pt k) (w k) g) (z (pt k))}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem routed176 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (z:ι→Fin c→ℂ)
    (hdist:∀j u,j≠u→blk j=blk u→(lc j≠lc u ∨ uo j≠uo u))
    (hdst:∀j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (hF:∀u,span ℂ (y '' {j|blk j=blk u}) ⊔ span ℂ (y '' {t|blk t=nxt (blk u)})=⊤)
    {κ:Type*} [Fintype κ] (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ)
    (inB:∀k j,w k j≠0→blk j=blk (pt k))
    (off:∀k j,w k j≠0→v j=0)
    (same:∀k j,w k j≠0→lc j=lc (pt k)→v (pt k)=0)
    (cross:∀k,∑ j,w k j • y j ∈ span ℂ (y '' {t|blk t=nxt (blk (pt k))}))
    (kill:∀k g,g≠toG k→ route174 lc uo vsc dst v y (pt k) (w k) g ∈ span ℂ (y '' {t|blk t=g}))
    (hcomp:∀g,span ℂ (family176 blk nxt lc uo vsc dst v y z pt toG w g)=⊤):
    ComplexSpanD a b c (Fintype.card ι):=by
  classical
  let UY : Fin a → Submodule ℂ (Fin b → ℂ) := fun g => span ℂ (y '' {t | blk t = g})
  let UZ : Fin a → Submodule ℂ (Fin c → ℂ) := fun g =>
    span ℂ (z '' {t | blk t = g}) ⊔ span ℂ (z '' {u | nxt (blk u) = g})
  refine routed175 (K := fun g => finrank ℂ ((Fin b → ℂ) ⧸ UY g))
    (ℓ := fun g => finrank ℂ ((Fin c → ℂ) ⧸ UZ g)) blk nxt lc uo vsc dst v y z
    (fun g => quotMat (UY g)) (fun g => quotMat (UZ g)) (fun g => quotMat_surjective _)
    (fun g y' h => (quotMat_mulVec_eq_zero _ _).mp h) (fun g z' h => (quotMat_mulVec_eq_zero _ _).mp h)
    hdist hdst hF pt toG w inB off same cross
    (fun k g ne=> (quotMat_mulVec_eq_zero _ _).mpr (kill k g ne)) (fun g => ?_)
  set L := PQ (quotMat (UY g)) (quotMat (UZ g))
  have hL : Function.Surjective L := PQ_surjective _ _ (quotMat_surjective _) (quotMat_surjective _)
  have hmap := congrArg (Submodule.map L) (hcomp g)
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr hL, Submodule.map_span] at hmap
  rw [eq_top_iff, ← hmap, span_le]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ((⟨t, ht, γ, rfl⟩ | ⟨t, ht, β, rfl⟩) | ⟨t, rfl⟩) | ⟨k, hk, rfl⟩
  · have : (quotMat (UY g)).mulVec (y t) = 0 :=
      (quotMat_mulVec_eq_zero _ _).mpr (subset_span ⟨t, ht, rfl⟩)
    simp only [L, PQ_tens, this, tens_zero_left]; exact zero_mem _
  · have : (quotMat (UZ g)).mulVec (z t) = 0 := by
      rw [quotMat_mulVec_eq_zero]
      rcases ht with ht | ht
      · exact mem_sup_left (subset_span ⟨t, ht, rfl⟩)
      · exact mem_sup_right (subset_span ⟨t, ht, rfl⟩)
    simp only [L, PQ_tens, this, tens_zero_right]; exact zero_mem _
  · simp only [L, PQ_tens]
    exact subset_span (Or.inl ⟨t, rfl⟩)
  · simp only [L, PQ_tens]
    exact subset_span (Or.inr ⟨k, hk, rfl⟩)


end
end RectangularH3.U2Jan
end

/- U2Split177 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Holds177 (P:(σ→ℂ)→Prop):Prop:=
  ∃q:MvPolynomial σ ℂ,q≠0 ∧ ∀x,MvPolynomial.eval x q≠0→P x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Holds177.get {P:(σ→ℂ)→Prop} (h:Holds177 P):∃x,P x:=by
  obtain ⟨q,nq,yes⟩:=h
  by_contra! all
  apply nq
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra neq
  exact all x (yes x neq)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Holds177.and {P Q:(σ→ℂ)→Prop}
    (p:Holds177 P) (q:Holds177 Q):Holds177 (fun x=>P x ∧ Q x):=by
  obtain ⟨f,hf,u⟩:=p
  obtain ⟨g,hg,v⟩:=q
  refine ⟨f*g,mul_ne_zero hf hg,fun x h=>?_⟩
  rw [map_mul] at h
  exact ⟨u x (left_ne_zero_of_mul h),v x (right_ne_zero_of_mul h)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Holds177.each {P:I→(σ→ℂ)→Prop}
    (h:∀i,Holds177 (P i)):Holds177 (fun x=>∀i,P i x):=by
  choose f hf u using h
  refine ⟨∏i,f i,Finset.prod_ne_zero_iff.mpr (fun i _=>hf i),?_⟩
  intro x nz i
  rw [map_prod] at nz
  exact u i x (Finset.prod_ne_zero_iff.mp nz i (mem_univ _))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def V177 (e:(I→ℂ) ≃ₗ[ℂ] E) (x:σ→ℂ) (p:I→MvPolynomial σ ℂ):E:=
  e (fun i=>MvPolynomial.eval x (p i))

omit [Fintype I] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem extend177 (e:(I→ℂ) ≃ₗ[ℂ] E) (S:(σ→ℂ)→Set E) (x:σ→ℂ)
    (h:∀v∈S x,∃p:I→MvPolynomial σ ℂ,V177 e x p=v ∧ ∀y,V177 e y p∈span ℂ (S y))
    (v:E) (hv:v∈span ℂ (S x)):
    ∃p:I→MvPolynomial σ ℂ,V177 e x p=v ∧ ∀y,V177 e y p∈span ℂ (S y):=by
  induction hv using Submodule.span_induction with
  | mem v hv=>exact h v hv
  | zero=>
    have z (y:σ→ℂ):V177 e y (fun _=>0)=0:=by simp [V177,show (fun _:I=>(0:ℂ))=0 by rfl]
    exact ⟨_,z x,fun y=>by rw [z];exact zero_mem _⟩
  | add v w _ _ ih iw=>
    obtain ⟨p,eq,vp⟩:=ih
    obtain ⟨q,eq',wq⟩:=iw
    have a (y:σ→ℂ):V177 e y (p+q)=V177 e y p+V177 e y q:=by
      unfold V177
      rw [←map_add]
      apply congrArg e
      funext i
      simp
    exact ⟨p+q,by rw [a,eq,eq'],fun y=>by rw [a];exact add_mem (vp y) (wq y)⟩
  | smul c v _ ih=>
    obtain ⟨p,eq,vp⟩:=ih
    have a (y:σ→ℂ):V177 e y (fun i=>MvPolynomial.C c*p i)=c • V177 e y p:=by
      unfold V177
      rw [←map_smul]
      apply congrArg e
      funext i
      simp
    exact ⟨fun i=>MvPolynomial.C c*p i,by rw [a,eq],fun y=>by rw [a];exact smul_mem _ c (vp y)⟩

end
end RectangularH3.U2Jan
end

/- U2Split178 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem top178 (e:(I→ℂ) ≃ₗ[ℂ] E) (S:(σ→ℂ)→Set E) (x:σ→ℂ)
    (top:span ℂ (S x)=⊤)
    (h:∀v∈S x,∃p:I→MvPolynomial σ ℂ,V177 e x p=v ∧ ∀y,V177 e y p∈span ℂ (S y)):
    Holds177 (fun y=>span ℂ (S y)=⊤):=by
  classical
  have one (j:I):e (fun i=>if i=j then 1 else 0)∈span ℂ (S x):=by rw [top];trivial
  choose p basis mem using fun j=>extend177 e S x h _ (one j)
  let M:Matrix I I (MvPolynomial σ ℂ):=Matrix.of fun i j=>p j i
  have point:M.map (MvPolynomial.eval x)=1:=by
    ext i j
    have u:=congrFun (e.injective (basis j)) i
    rw [Matrix.one_apply]
    exact u
  refine ⟨M.det,fun bad=>?_,fun y hy=>?_⟩
  · have t:=det_map_eval M x
    rw [point,Matrix.det_one,bad,map_zero] at t
    exact one_ne_zero t
  let A:=M.map (MvPolynomial.eval y)
  have u:IsUnit A.det:=(isUnit_iff_ne_zero.mpr (by unfold A;rw [det_map_eval];exact hy))
  change span ℂ (S y)=⊤
  rw [eq_top_iff]
  intro v _
  let q:=A⁻¹.mulVec (e.symm v)
  have qv:A.mulVec q=e.symm v:=by
    unfold q
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A u,Matrix.one_mulVec]
  have eq:∑j,q j • V177 e y (p j)=v:=by
    simp only [V177,←map_smul,←map_sum]
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply,←qv]
    funext i
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_congr rfl (fun j _=>?_ )
    exact mul_comm _ _
  rw [←eq]
  exact sum_mem (fun j _=>smul_mem _ (q j) (mem j y))

end
end RectangularH3.U2Jan
end

/- U2Split179 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def RV179 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (u:ι) (W:ι→MvPolynomial σ ℂ)
    (g:Fin a) (i:Fin b):MvPolynomial σ ℂ:=
  C (ev (dst u) g) * (∑ j, (if j≠u ∧ lc j=lc u
    then W j * C ((vsc j-vsc u)/(uo j-uo u)) else 0) * Y j i) +
  C (v u g) * (∑ j, (-(W j * C ((lc j-lc u)⁻¹))) * Y j i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rv179 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (u:ι) (W:ι→MvPolynomial σ ℂ)
    (g:Fin a) (x:σ→ℂ):
    evV x (RV179 lc uo vsc dst v Y u W g)=
      route174 lc uo vsc dst v (fun j=>evV x (Y j)) u (fun j=>eval x (W j)) g:=by
  funext i
  simp only [evV,RV179,route174,jvec,star173,map_add,map_mul,map_sum,map_neg,
    eval_C,apply_ite (eval x),map_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,div_eq_mul_inv]

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem first179 (Y:ι→Fin b→MvPolynomial σ ℂ) (s t:Set ι)
    (hx:∃x:σ→ℂ,span ℂ ((fun u=>evV x (Y u)) '' s) ⊔
       span ℂ ((fun u=>evV x (Y u)) '' t)=⊤):
    Holds177 (fun x=>span ℂ ((fun u=>evV x (Y u)) '' s) ⊔
      span ℂ ((fun u=>evV x (Y u)) '' t)=⊤):=by
  obtain ⟨x,hx⟩:=hx
  simp only [←span_union,←Set.image_union] at hx ⊢
  refine top178 (LinearEquiv.refl ℂ (Fin b→ℂ))
    (fun z=>(fun u=>evV z (Y u)) '' (s ∪ t)) x hx ?_
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨Y u,rfl,fun z=>subset_span ⟨u,hu,rfl⟩⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def fam179 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (Z:ι→Fin c→MvPolynomial σ ℂ)
    (pt:κ→ι) (toG:κ→Fin a) (W:κ→ι→MvPolynomial σ ℂ) (g:Fin a) (x:σ→ℂ):=
  family176 blk nxt lc uo vsc dst v (fun u=>evV x (Y u)) (fun u=>evV x (Z u))
    pt toG (fun k j=>eval x (W k j)) g

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem one179 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (Z:ι→Fin c→MvPolynomial σ ℂ)
    (pt:κ→ι) (toG:κ→Fin a) (W:κ→ι→MvPolynomial σ ℂ) (g:Fin a)
    (hx:∃x,span ℂ (fam179 blk nxt lc uo vsc dst v Y Z pt toG W g x)=⊤):
    Holds177 (fun x=>span ℂ (fam179 blk nxt lc uo vsc dst v Y Z pt toG W g x)=⊤):=by
  obtain ⟨x,hx⟩:=hx
  refine top178 (curryE b c) _ x hx ?_
  have vec (P:Fin b→MvPolynomial σ ℂ) (Q:Fin c→MvPolynomial σ ℂ) (z:σ→ℂ):
      V177 (curryE b c) z (tensP P Q)=tens (evV z P) (evV z Q):=by
    funext i j
    exact eval_tensP z P Q (i,j)
  have co {n:Nat} (w:Fin n→ℂ) (z:σ→ℂ):evV z (fun i=>C (w i))=w:=by
    funext i;simp [evV]
  rintro _ (((⟨t,ht,γ,rfl⟩|⟨t,ht,β,rfl⟩)|⟨t,rfl⟩)|⟨k,hk,rfl⟩)
  · refine ⟨tensP (Y t) (fun i=>C (γ i)),by rw [vec,co],fun z=>subset_span ?_⟩
    exact .inl (.inl (.inl ⟨t,ht,γ,by rw [vec,co]⟩))
  · refine ⟨tensP (fun i=>C (β i)) (Z t),by rw [vec,co],fun z=>subset_span ?_⟩
    exact .inl (.inl (.inr ⟨t,ht,β,by rw [vec,co]⟩))
  · refine ⟨tensP (Y t) (Z t),vec _ _ _,fun z=>subset_span ?_⟩
    exact .inl (.inr ⟨t,vec _ _ z⟩)
  refine ⟨tensP (RV179 lc uo vsc dst v Y (pt k) (W k) g) (Z (pt k)),
    by rw [vec,rv179],fun z=>subset_span ?_⟩
  exact .inr ⟨k,hk,by rw [vec,rv179]⟩

end
end RectangularH3.U2Jan
end

/- U2Split180 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

variable [Fintype κ]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Compatible180 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ):Prop:=
  (∀k j,w k j≠0→blk j=blk (pt k)) ∧
  (∀k j,w k j≠0→v j=0) ∧
  (∀k j,w k j≠0→lc j=lc (pt k)→v (pt k)=0) ∧
  (∀k,∑ j,w k j • y j ∈ span ℂ (y '' {t|blk t=nxt (blk (pt k))})) ∧
  (∀k g,g≠toG k→ route174 lc uo vsc dst v y (pt k) (w k) g ∈ span ℂ (y '' {t|blk t=g}))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem generic180 (blk:ι→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (Y:ι→Fin b→MvPolynomial σ ℂ) (Z:ι→Fin c→MvPolynomial σ ℂ)
    (pt:κ→ι) (toG:κ→Fin a) (W:κ→ι→MvPolynomial σ ℂ)
    (hdist:∀j u,j≠u→blk j=blk u→(lc j≠lc u ∨ uo j≠uo u))
    (hdst:∀j u,blk j=blk u→lc j=lc u→dst j=dst u)
    (hF:∀u,∃x:σ→ℂ,span ℂ ((fun t=>evV x (Y t)) '' {j|blk j=blk u}) ⊔
       span ℂ ((fun t=>evV x (Y t)) '' {t|blk t=nxt (blk u)})=⊤)
    (ok:Holds177 (fun x=>Compatible180 blk nxt lc uo vsc dst v (fun j=>evV x (Y j))
      pt toG (fun k j=>eval x (W k j))))
    (hit:∀g,∃x,span ℂ (fam179 blk nxt lc uo vsc dst v Y Z pt toG W g x)=⊤):
    ComplexSpanD a b c (Fintype.card ι):=by
  have adj:=Holds177.each (P:=fun u x=>span ℂ ((fun t=>evV x (Y t)) '' {j|blk j=blk u}) ⊔
      span ℂ ((fun t=>evV x (Y t)) '' {t|blk t=nxt (blk u)})=⊤)
      (fun u=>first179 Y _ _ (hF u))
  have all:=Holds177.each (P:=fun g x=>span ℂ (fam179 blk nxt lc uo vsc dst v Y Z pt toG W g x)=⊤)
      (fun g=>one179 blk nxt lc uo vsc dst v Y Z pt toG W g (hit g))
  obtain ⟨x,⟨inB,off,same,cross,kill⟩,both,each⟩:=(ok.and (adj.and all)).get
  exact routed176 blk nxt lc uo vsc dst v (fun u=>evV x (Y u)) (fun u=>evV x (Z u))
    hdist hdst both pt toG (fun k j=>eval x (W k j)) inB off same cross kill each

end
end RectangularH3.U2Jan
end

/- U2Split181 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def level181 (i:Fin 3):ℂ:=if i=0 then 1 else if i=1 then -1 else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem inject181 :Function.Injective level181:=by
  intro i j
  fin_cases i <;>fin_cases j <;>norm_num [level181]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def mark181 (tag:ι→Fin 3) (blk:ι→Fin a) (A B:Fin a→Fin a) (i:ι):Fin a→ℂ:=
  if tag i=2 then fun g=>if g=A (blk i) ∨ g=B (blk i) then 1 else 0 else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def out181 (tag:ι→Fin 3) (blk:ι→Fin a) (A B:Fin a→Fin a) (i:ι):Fin a:=
  if tag i=1 then B (blk i) else A (blk i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def sub181 (tag:ι→Fin 3) (y:ι→Fin b→ℂ) (w:ι→ℂ) (k:Fin 3):Fin b→ℂ:=
  ∑j,if tag j=k then w j • y j else 0

omit [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ordinary181 (tag:ι→Fin 3) (y:ι→Fin b→ℂ) (w:ι→ℂ) (h:∀j,w j≠0→tag j≠2):
    ∑ j,w j • y j = sub181 tag y w 0 + sub181 tag y w 1:=by
  unfold sub181
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _=>?_
  by_cases e:w j=0
  · simp [e]
  have hn:=h j e
  have cases:tag j=0 ∨ tag j=1:=by omega
  rcases cases with e|e <;>simp [e]

omit [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem special181 (tag:ι→Fin 3) (y:ι→Fin b→ℂ) (w:ι→ℂ) (u:ι) (s:tag u=2):
    star173 (level181 ∘ tag) y u w = sub181 tag y w 1 - sub181 tag y w 0:=by
  unfold sub181 star173
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _=>?_
  have t:tag j=0 ∨ tag j=1 ∨ tag j=2:=by omega
  rcases t with r|r|r <;>simp [level181,r,s,div_neg]

end
end RectangularH3.U2Jan
end

/- U2Split182 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Setup182 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (y:ι→Fin b→ℂ) (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ):Prop:=
  (∀k j,w k j≠0→blk j=blk (pt k) ∧ tag j≠2) ∧
  (∀k,tag (pt k)≠2→toG k=out181 tag blk A B (pt k)) ∧
  (∀k,sub181 tag y (w k) 0 + sub181 tag y (w k) 1 ∈
      span ℂ (y '' {t|blk t=nxt (blk (pt k))})) ∧
  (∀k,tag (pt k)=2→∀g,g≠toG k→(g=A (blk (pt k)) ∨ g=B (blk (pt k)))→
      sub181 tag y (w k) 1 - sub181 tag y (w k) 0 ∈ span ℂ (y '' {t|blk t=g}))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem compat182 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (y:ι→Fin b→ℂ) (pt:κ→ι) (toG:κ→Fin a) (w:κ→ι→ℂ)
    (h:Setup182 blk nxt A B tag y pt toG w):
    Compatible180 blk nxt (level181 ∘ tag) uo vsc (out181 tag blk A B)
      (mark181 tag blk A B) y pt toG w:=by
  obtain ⟨h0,h1,h2,h3⟩:=h
  refine ⟨fun k j e=>(h0 k j e).1,fun k j e=>?_,fun k j e he=>?_,fun k=>?_,?_⟩
  · simp [mark181,(h0 k j e).2]
  · have hn:tag (pt k)≠2:=by rw [←inject181 he];exact (h0 k j e).2
    simp [mark181,hn]
  · rw [ordinary181 tag y _ (fun j e=>(h0 k j e).2)]
    exact h2 k
  intro k g hg
  by_cases z:tag (pt k)=2
  · rw [special174 (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B) y (pt k) (w k) g (fun j e he=>(h0 k j e).2 ((inject181 he).trans z)),
      special181 _ _ _ _ z]
    by_cases v:g=A (blk (pt k)) ∨ g=B (blk (pt k))
    · simpa [mark181,z,v] using h3 k z g hg v
    · simp [mark181,z,v]
  rw [on174 _ _ _ _ _ _ _ _ _ (by simp [mark181,z]),if_neg (by rwa [←h1 k z])]
  exact zero_mem _

end
end RectangularH3.U2Jan
end

/- U2Split183 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def move183 (C:Matrix ι ι ℂ) (D:ι→E) (j:ι):E:=∑i,C j i • D i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def mask183 {R : Type*} [CommRing R] (blk:ι→Fin a) (tag:ι→Fin 3)
    (C:Matrix ι ι R) (p j:ι):R:=
  if blk j=blk p ∧ tag j=tag p then C.adjugate p j else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Sparse183 {R:Type*} [Zero R] (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι R):Prop:=
  ∀j i,C j i≠0→blk j=blk i ∧ tag j=tag i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem calc183 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (h:Sparse183 blk tag C) (p i:ι):
    ∑j,mask183 blk tag C p j * C j i=if p=i then C.det else 0:=by
  by_cases e:blk i=blk p ∧ tag i=tag p
  · have w:(C.adjugate*C) p i=if p=i then C.det else 0:=by
      rw [Matrix.adjugate_mul]
      simp [Matrix.smul_apply,Matrix.one_apply,mul_ite]
    rw [←w,Matrix.mul_apply]
    refine sum_congr rfl fun j _=>?_
    by_cases z:C j i=0
    · simp [z]
    obtain ⟨hb,ht⟩:=h j i z
    simp [mask183,hb,ht,e.1,e.2]
  have ne:p≠i:=by rintro rfl;exact e ⟨rfl,rfl⟩
  rw [if_neg ne]
  apply sum_eq_zero
  intro j _
  by_cases z:C j i=0
  · simp [z]
  obtain ⟨hb,ht⟩:=h j i z
  simp only [mask183,hb,ht,if_neg e,zero_mul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem recover183 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (h:Sparse183 blk tag C) (D:ι→E) (p:ι):
    ∑j,mask183 blk tag C p j • move183 C D j=C.det • D p:=by
  simp only [move183,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,calc183 blk tag C h]
  simp [ite_smul]

end
end RectangularH3.U2Jan
end

/- U2Split184 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem inherit184 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (h:Sparse183 blk tag C) (D:ι→E) (g:Fin a) (v:E)
    (hv:v∈span ℂ (D '' {i|blk i=g})):
    C.det • v∈span ℂ (move183 C D '' {i|blk i=g}):=by
  induction hv using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨p,hp,rfl⟩:=hx
    rw [← recover183 blk tag C h D p]
    apply Submodule.sum_mem
    intro j _
    by_cases e:blk j=blk p ∧ tag j=tag p
    · exact Submodule.smul_mem _ _ (subset_span ⟨j,e.1.trans hp,rfl⟩)
    simp [mask183,e]
  | zero=>simp
  | add x y _ _ hx hy=>rw [smul_add];exact add_mem hx hy
  | smul r x _ hx=>rw [smul_comm];exact Submodule.smul_mem _ _ hx

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pair184 {R:Type*} [CommRing R] (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι R)
    (p q j:ι):R:=mask183 blk tag C p j + mask183 blk tag C q j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem line184 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (h:Sparse183 blk tag C) (D:ι→Fin b→ℂ) (p q:ι) (hp:tag p=0) (hq:tag q=1):
    sub181 tag (move183 C D) (pair184 blk tag C p q) 0=C.det • D p ∧
    sub181 tag (move183 C D) (pair184 blk tag C p q) 1=C.det • D q:=by
  rw [←recover183 blk tag C h D p,←recover183 blk tag C h D q]
  constructor <;>refine sum_congr rfl fun j _=>?_
  all_goals
    have t:tag j=0 ∨ tag j=1 ∨ tag j=2:=by omega
    rcases t with r|r|r <;>simp [pair184,mask183,r,hp,hq]

end
end RectangularH3.U2Jan
end

/- U2Split185 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Diagram185 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→E):Prop where
  slots:∀k,blk (p k)=blk (pt k) ∧ tag (p k)=0 ∧ blk (q k)=blk (pt k) ∧ tag (q k)=1
  dest:∀k,tag (pt k)≠2→toG k=out181 tag blk A B (pt k)
  join:∀k,D (p k)+D (q k) ∈ span ℂ (D '' {t|blk t=nxt (blk (pt k))})
  diff:∀k,tag (pt k)=2→∀g,g≠toG k→(g=A (blk (pt k)) ∨ g=B (blk (pt k)))→
      D (q k)-D (p k) ∈ span ℂ (D '' {t|blk t=g})

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem map185 (φ:E→ₗ[ℂ](Fin b→ℂ)) (D:ι→E) (s:Set ι) (v:E) (h:v∈span ℂ (D '' s)):
    φ v ∈ span ℂ ((φ ∘ D) '' s):=by
  rw [Set.image_comp,←Submodule.map_span]
  exact ⟨v,h,rfl⟩

variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3}
    {pt p q:κ→ι} {toG:κ→Fin a} {D:ι→E}

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Diagram185.transform (d:Diagram185 blk nxt A B tag pt p q toG D) (φ:E→ₗ[ℂ](Fin b→ℂ)):
    Diagram185 blk nxt A B tag pt p q toG (φ ∘ D):=by
  refine ⟨d.slots,d.dest,fun k=>?_,fun k z g ne e=>?_⟩
  · simpa only [map_add,Function.comp_apply] using map185 φ D _ _ (d.join k)
  simpa only [map_sub,Function.comp_apply] using map185 φ D _ _ (d.diff k z g ne e)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Diagram185.realize {D:ι→Fin b→ℂ} (d:Diagram185 blk nxt A B tag pt p q toG D)
    (C:Matrix ι ι ℂ) (h:Sparse183 blk tag C):
    Setup182 blk nxt A B tag (move183 C D) pt toG (fun k=>pair184 blk tag C (p k) (q k)):=by
  have rows:=fun k=>line184 blk tag C h D (p k) (q k) (d.slots k).2.1 (d.slots k).2.2.2
  refine ⟨fun k j e=>?_,d.dest,fun k=>?_,fun k z g ne e=>?_⟩
  · obtain ⟨bp,tp,bq,tq⟩:=d.slots k
    simp only [pair184,mask183,bp,tp,bq,tq] at e
    by_contra bad
    have n0:¬(blk j=blk (pt k) ∧ tag j=0):=fun v=>bad ⟨v.1,by simp [v.2]⟩
    have n1:¬(blk j=blk (pt k) ∧ tag j=1):=fun v=>bad ⟨v.1,by simp [v.2]⟩
    simp [n0,n1] at e
  · rw [(rows k).1,(rows k).2,←smul_add]
    exact inherit184 blk tag C h D _ _ (d.join k)
  rw [(rows k).1,(rows k).2,←smul_sub]
  exact inherit184 blk tag C h D _ _ (d.diff k z g ne e)

end
end RectangularH3.U2Jan
end

/- U2Split186 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def change186 (blk:ι→Fin a) (tag:ι→Fin 3) (x:σ→ℂ) (R:Matrix ι ι (MvPolynomial σ ℂ)):
    Matrix ι ι ℂ:=Matrix.of fun j i=>
  if blk j=blk i ∧ tag j=tag i then eval x (R j i) else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def keep186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ)):
    Matrix ι ι (MvPolynomial σ ℂ):=Matrix.of fun j i=>
  if blk j=blk i ∧ tag j=tag i then R j i else 0

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sparse186 (blk:ι→Fin a) (tag:ι→Fin 3) (x:σ→ℂ) (R:Matrix ι ι (MvPolynomial σ ℂ)):
    Sparse183 blk tag (change186 blk tag x R):=by
  intro j i h
  by_contra z
  simp [change186,z] at h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def poly186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ))
    (D:ι→Fin b→MvPolynomial σ ℂ) (j:ι) (k:Fin b):MvPolynomial σ ℂ:=
  ∑i,keep186 blk tag R j i * D i k

omit [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mv186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ))
    (D:ι→Fin b→MvPolynomial σ ℂ) (x:σ→ℂ):
    (fun j=>evV x (poly186 blk tag R D j))=
       move183 (change186 blk tag x R) (fun j=>evV x (D j)):=by
  funext j k
  simp only [evV,poly186,move183,map_sum,map_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _=>?_
  simp [keep186,change186,apply_ite (eval x)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem adj186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ)) (x:σ→ℂ)
    (p j:ι):
    eval x (mask183 blk tag (keep186 blk tag R) p j)=mask183 blk tag (change186 blk tag x R) p j:=by
  have e:(eval x).mapMatrix (keep186 blk tag R)=change186 blk tag x R:=by
    ext t i
    simp [keep186,change186,apply_ite (eval x)]
  have a:=(eval x).map_adjugate (keep186 blk tag R)
  change (eval x).mapMatrix (keep186 blk tag R).adjugate= ((eval x).mapMatrix (keep186 blk tag R)).adjugate at a
  rw [e] at a
  have b:eval x ((keep186 blk tag R).adjugate p j)=(change186 blk tag x R).adjugate p j:=
    congrFun (congrFun a p) j
  simp [mask183,apply_ite (eval x),b]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pair186 (blk:ι→Fin a) (tag:ι→Fin 3) (R:Matrix ι ι (MvPolynomial σ ℂ)) (x:σ→ℂ)
    (p q:κ→ι):
    (fun k j=>eval x (pair184 blk tag (keep186 blk tag R) (p k) (q k) j))=
      fun k=>pair184 blk tag (change186 blk tag x R) (p k) (q k):=by
  funext k j
  simp only [pair184,map_add,adj186]

end
end RectangularH3.U2Jan
end

/- U2Split187 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable [Fintype κ]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def full187 (blk:ι→Fin a) (nxt:Fin a→Fin a) (u:ι) (y:ι→Fin b→ℂ):Prop:=
  span ℂ (y '' {j|blk j=blk u}) ⊔ span ℂ (y '' {t|blk t=nxt (blk u)})=⊤

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def hit187 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a)
    (g:Fin a) (D:ι→Fin b→ℂ) (C:Matrix ι ι ℂ) (z:ι→Fin c→ℂ):Prop:=
  span ℂ (family176 blk nxt (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B)
    (move183 C D) z pt toG (fun k=>pair184 blk tag C (p k) (q k)) g)=⊤

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem poly187 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a)
    (D:ι→Fin b→MvPolynomial σ ℂ) (R:Matrix ι ι (MvPolynomial σ ℂ)) (Z:ι→Fin c→MvPolynomial σ ℂ)
    (dist:∀j u,j≠u→blk j=blk u→tag j=tag u→uo j≠uo u)
    (safe:Holds177 (fun x=>Diagram185 blk nxt A B tag pt p q toG (fun j=>evV x (D j))))
    (hF:∀u,∃x:σ→ℂ,full187 blk nxt u (move183 (change186 blk tag x R) (fun j=>evV x (D j))))
    (hG:∀g,∃x:σ→ℂ,hit187 blk nxt A B tag uo vsc pt p q toG g (fun j=>evV x (D j))
        (change186 blk tag x R) (fun j=>evV x (Z j))):
    ComplexSpanD a b c (Fintype.card ι):=by
  refine generic180 blk nxt (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B)
    (poly186 blk tag R D) Z pt toG (fun k=>pair184 blk tag (keep186 blk tag R) (p k) (q k))
    (fun j u ne eq=>or_iff_not_imp_left.mpr fun he=>dist j u ne eq (inject181 (not_not.mp he)))
    (fun j u he hl=>?_) (fun u=>?_) ?_ (fun g=>?_)
  · simp only [out181,inject181 hl,he]
  · obtain ⟨x,e⟩:=hF u
    exact ⟨x,by rw [mv186];exact e⟩
  · obtain ⟨f,nz,h⟩:=safe
    refine ⟨f,nz,fun x hx=>?_⟩
    dsimp only
    rw [mv186,pair186]
    exact compat182 _ _ _ _ _ _ _ _ _ _ _ ((h x hx).realize _ (sparse186 blk tag x R))
  obtain ⟨x,e⟩:=hG g
  refine ⟨x,?_⟩
  unfold fam179
  rw [mv186,pair186]
  exact e

end
end RectangularH3.U2Jan
end

/- DuetU2.ReceiverQuot -/
section
/-!
# 受け手の条件を商 `V_g = C^K ⊗ C^ℓ` で述べる

`receiver_generic` の受け手の条件（`recvSet` が `C^b ⊗ C^c` を張る）は、商写像 `P : C^b → C^K`、
`Q : C^c → C^ℓ`（`ker P ⊆ span {y_t : blk t = g}`、`ker Q ⊆ span {z_t : blk t = g または nxt (blk t) = g}`、
`Q` は全射）による像

  `{P y_α ⊗ Q z_α}（通常列） ∪ {P jvec ⊗ Q z_u}（送られる列）`

が `C^K ⊗ C^ℓ` を張ることから従う（`recv_of_quot`）。論文の「残る空間は ⊕ V_g、V_g = C^{K_g} ⊗ C^{ℓ_g}」の
一成分版である。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule


/- 一成分の核の分解：`P ⊗ Q` の核は `ker P ⊗ C + B ⊗ ker Q` に入る。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ker_PQ_le {k l b c : ℕ} (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ)
    (hQ : Function.Surjective Q.mulVec) (S : Submodule ℂ (Fin b → Fin c → ℂ))
    (hP0 : ∀ y γ, P.mulVec y = 0 → tens y γ ∈ S) (hQ0 : ∀ β z, Q.mulVec z = 0 → tens β z ∈ S) :
    LinearMap.ker (PQ P Q) ≤ S := by
  intro M hM
  rw [LinearMap.mem_ker] at hM
  choose Rv hRv using fun l' : Fin l => hQ (eu l')
  have hQR : ∀ (l' l'' : Fin l), ∑ m, Q l' m * Rv l'' m = if l' = l'' then 1 else 0 := by
    intro l' l''
    have := congrFun (hRv l'') l'
    simpa [Matrix.mulVec, dotProduct, eu] using this
  let VQ : Fin b → Fin l → ℂ := fun j l' => ∑ m, M j m * Q l' m
  let row : Fin b → Fin c → ℂ := fun j m => M j m - ∑ l', VQ j l' * Rv l' m
  have hrow : ∀ j, Q.mulVec (row j) = 0 := by
    intro j; funext l'
    simp only [Matrix.mulVec, dotProduct, row, mul_sub, sum_sub_distrib, mul_sum, Pi.zero_apply]
    rw [sum_comm (s := univ) (t := univ)]
    have : ∑ l'', ∑ m, Q l' m * (VQ j l'' * Rv l'' m) = VQ j l' := by
      simp_rw [show ∀ l'' m, Q l' m * (VQ j l'' * Rv l'' m) = VQ j l'' * (Q l' m * Rv l'' m)
        from fun _ _ => by ring, ← mul_sum, hQR]
      simp
    rw [this]; simp only [VQ]; rw [sub_eq_zero]
    exact sum_congr rfl (fun _ _ => by ring)
  have hcol : ∀ l', P.mulVec (fun j => VQ j l') = 0 := by
    intro l'; funext k'
    have := congrFun (congrFun hM k') l'
    simp only [PQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, VQ, mul_sum, Pi.zero_apply]
    rw [← this]; exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  have hdec : M = (∑ j, tens (eu j) (row j)) + ∑ l', tens (fun j => VQ j l') (Rv l') := by
    funext j m
    simp only [Finset.sum_apply, Pi.add_apply, tens, eu, row]
    rw [sum_eq_single j (fun j' _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [if_true, one_mul]
    ring
  rw [hdec]
  exact add_mem (sum_mem (fun j _ => hQ0 _ _ (hrow j))) (sum_mem (fun l' _ => hP0 _ _ (hcol l')))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- **受け手の条件を商で述べる。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem recv_of_quot {k l : ℕ} (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (P : Matrix (Fin k) (Fin b) ℂ) (Q : Matrix (Fin l) (Fin c) ℂ) (hQ : Function.Surjective Q.mulVec)
    (hPk : ∀ y', P.mulVec y' = 0 → y' ∈ span ℂ (y '' {t | blk t = g}))
    (hQk : ∀ z', Q.mulVec z' = 0 → z' ∈ span ℂ (z '' {t | blk t = g ∨ nxt (blk t) = g}))
    (hspan : span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (P.mulVec (y (t3i k'))) (Q.mulVec (z (t3i k')))} ∪
      {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (P.mulVec (jvec lc uo vsc y u w)) (Q.mulVec (z u))}) = ⊤) :
    span ℂ (recvSet blk nxt lc uo vsc dst y z Wsp t3i g3 g) = ⊤ := by
  classical
  set S := span ℂ (recvSet blk nxt lc uo vsc dst y z Wsp t3i g3 g)
  have hP0 : ∀ y' γ, P.mulVec y' = 0 → tens y' γ ∈ S := by
    intro y' γ h
    have hle : span ℂ (y '' {t | blk t = g}) ≤ S.comap (tensL1 γ) := by
      rw [span_le]; rintro _ ⟨t, ht, rfl⟩
      exact subset_span (Or.inl (Or.inl (Or.inl ⟨t, ht, γ, rfl⟩)))
    exact hle (hPk y' h)
  have hQ0 : ∀ β z', Q.mulVec z' = 0 → tens β z' ∈ S := by
    intro β z' h
    have hle : span ℂ (z '' {t | blk t = g ∨ nxt (blk t) = g}) ≤ S.comap (tensL2 β) := by
      rw [span_le]; rintro _ ⟨t, ht, rfl⟩
      exact subset_span (Or.inl (Or.inl (Or.inr ⟨t, ht, β, rfl⟩)))
    exact hle (hQk z' h)
  have hker := ker_PQ_le P Q hQ S hP0 hQ0
  set R := {x | ∃ k', g3 k' = g ∧ x = tens (y (t3i k')) (z (t3i k'))} ∪
    {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (jvec lc uo vsc y u w) (z u)}
  have himg : PQ P Q '' R = {x | ∃ k', g3 k' = g ∧ x = tens (P.mulVec (y (t3i k'))) (Q.mulVec (z (t3i k')))} ∪
      {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (P.mulVec (jvec lc uo vsc y u w)) (Q.mulVec (z u))} := by
    ext x; constructor
    · rintro ⟨_, (⟨k', hk, rfl⟩ | ⟨u, hu, w, hw, rfl⟩), rfl⟩
      · exact Or.inl ⟨k', hk, PQ_tens _ _ _ _⟩
      · exact Or.inr ⟨u, hu, w, hw, PQ_tens _ _ _ _⟩
    · rintro (⟨k', hk, rfl⟩ | ⟨u, hu, w, hw, rfl⟩)
      · exact ⟨_, Or.inl ⟨k', hk, rfl⟩, PQ_tens _ _ _ _⟩
      · exact ⟨_, Or.inr ⟨u, hu, w, hw, rfl⟩, PQ_tens _ _ _ _⟩
  have htop := span_top_of_quot (PQ P Q) S R hker (by rw [himg]; exact hspan)
  rw [eq_top_iff, ← htop]
  refine sup_le le_rfl (span_le.mpr ?_)
  rintro _ (⟨k', hk, rfl⟩ | ⟨u, hu, w, hw, rfl⟩)
  · exact subset_span (Or.inl (Or.inr ⟨k', hk, rfl⟩))
  · exact subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)

end RectangularH3.DuetU2
end

/- U2Split191 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {K l:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def short191 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a) (uo vsc:ι→ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (Y:ι→Fin K→ℂ) (Z:ι→Fin l→ℂ) (C:Matrix ι ι ℂ):
    Submodule ℂ (Fin K→Fin l→ℂ):=
  span ℂ ({x|∃t,x=tens (Y t) (Z t)} ∪ {x|∃k,toG k=g ∧ x=tens
    (route174 (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B) Y (pt k)
       (pair184 blk tag C (p k) (q k)) g) (Z (pt k))})

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem route191 (lc uo vsc:ι→ℂ) (dst:ι→Fin a) (v:ι→Fin a→ℂ)
    (y:ι→Fin b→ℂ) (u:ι) (w:ι→ℂ) (g:Fin a) (P:Matrix (Fin K) (Fin b) ℂ):
    P.mulVec (route174 lc uo vsc dst v y u w g)=
      route174 lc uo vsc dst v (P.mulVec ∘ y) u w g:=by
  change P.mulVecLin _=_
  simp only [route174,jvec,star173,map_add,map_smul,map_sum,Function.comp_apply,
    Matrix.mulVecLin_apply]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem project191 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a)
    (g:Fin a) (D:ι→Fin b→ℂ) (C:Matrix ι ι ℂ) (z:ι→Fin c→ℂ)
    (P:Matrix (Fin K) (Fin b) ℂ) (Q:Matrix (Fin l) (Fin c) ℂ) (hQ:Function.Surjective Q.mulVec)
    (hPk:∀y',P.mulVec y'=0→y'∈span ℂ (move183 C D '' {t|blk t=g}))
    (hQk:∀z',Q.mulVec z'=0→z'∈span ℂ (z '' {t|blk t=g ∨ nxt (blk t)=g}))
    (full:short191 blk tag A B uo vsc pt p q toG g (P.mulVec ∘ move183 C D) (Q.mulVec ∘ z) C=⊤):
    hit187 blk nxt A B tag uo vsc pt p q toG g D C z:=by
  let y:=move183 C D
  let S:=span ℂ (family176 blk nxt (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B)
    y z pt toG (fun k=>pair184 blk tag C (p k) (q k)) g)
  have hP0:∀ y' γ,P.mulVec y'=0→tens y' γ∈S:=by
    intro y' γ h
    have hle:span ℂ (y '' {t|blk t=g}) ≤ S.comap (tensL1 γ):=by
      rw [span_le]
      rintro _ ⟨t,ht,rfl⟩
      exact subset_span (.inl (.inl (.inl ⟨t,ht,γ,rfl⟩)))
    exact hle (hPk y' h)
  have hQ0:∀ β z',Q.mulVec z'=0→tens β z'∈S:=by
    intro β z' h
    have hle:span ℂ (z '' {t|blk t=g ∨ nxt (blk t)=g}) ≤ S.comap (tensL2 β):=by
      rw [span_le]
      rintro _ ⟨t,ht,rfl⟩
      exact subset_span (.inl (.inl (.inr ⟨t,ht,β,rfl⟩)))
    exact hle (hQk z' h)
  have ker:=ker_PQ_le P Q hQ S hP0 hQ0
  have img:S.map (PQ P Q)=⊤:=by
    rw [eq_top_iff,←full]
    apply span_le.mpr
    rintro _ (⟨t,rfl⟩|⟨k,hk,rfl⟩)
    · exact ⟨tens (y t) (z t),subset_span (.inl (.inr ⟨t,rfl⟩)),PQ_tens _ _ _ _⟩
    let w:=pair184 blk tag C (p k) (q k)
    let v:=route174 (level181 ∘ tag) uo vsc (out181 tag blk A B) (mark181 tag blk A B) y (pt k) w g
    refine ⟨tens v (z (pt k)),subset_span (.inr ⟨k,hk,rfl⟩),?_⟩
    rw [PQ_tens]
    unfold v
    rw [route191]
    rfl
  have t:=congrArg (Submodule.comap (PQ P Q)) img
  rw [Submodule.comap_map_eq,Submodule.comap_top,sup_eq_left.mpr ker] at t
  exact t

end
end RectangularH3.U2Jan
end

/- U2Central57 -/
section
namespace RectangularH3.U2Jan
open Matrix Submodule
noncomputable section
variable {a b:ℕ} {I A:Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def curve57 [Fintype A] (b:ℕ) (x:A) (k:Fin b):ℂ:=
  ((Fintype.equivFin A x).val:ℂ)^k.val

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem system57 [Fintype A] [Fintype I] (v:I→A) (hv:Function.Injective v)
    (bound:Fintype.card I≤b) : LinearIndependent ℂ (fun i=>curve57 b (v i)):=by
  let q:=Fintype.card I
  let lab:=Fintype.equivFin I
  let t:Fin q→ℂ:=fun i=>(Fintype.equivFin A (v (lab.symm i))).val
  have it:Function.Injective t:=by
    intro i j h
    exact lab.symm.injective (hv ((Fintype.equivFin A).injective (Fin.ext (Nat.cast_injective (R:=ℂ) h))))
  let restrict:(Fin b→ℂ)→ₗ[ℂ](Fin q→ℂ):={
    toFun:=fun f j=>f (Fin.castLE bound j)
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}
  apply LinearIndependent.of_comp restrict
  have base:=Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr it)
  have re:=base.comp lab lab.injective
  have same:(restrict ∘ (fun i=>curve57 b (v i)))=(fun i=>vandermonde t (lab i)):=by
    funext i j
    change curve57 b (v i) (Fin.castLE bound j)=t (lab i)^j.val
    simp [curve57,t]
  rw [same]
  exact re

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev ID57 (d f:Fin a→ℕ):=(Σ i,Fin (d i)) ⊕ (Σ i,Fin (f i))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Lab57 (prv:Fin a→Fin a) (d f:Fin a→ℕ) (i:Fin a):=
  Fin (d i) ⊕ Fin (d (prv i)) ⊕ Fin (f i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tag57 {d f:Fin a→ℕ} {prv:Fin a→Fin a} (i:Fin a) : Lab57 prv d f i→ID57 d f:=
  Sum.elim (fun r=>.inl ⟨i,r⟩) (Sum.elim (fun r=>.inl ⟨prv i,r⟩) (fun r=>.inr ⟨i,r⟩))

variable {d f:Fin a→ℕ} {prv nxt:Fin a→Fin a}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tagInj57 (i:Fin a) (ne:prv i≠i):Function.Injective (tag57 (d:=d) (f:=f) (prv:=prv) i):=by
  rintro (x|x|x) (y|y|y) eq <;> simp [tag57,ne,Ne.symm ne] at eq ⊢ <;> grind

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def joined57 (i j:Fin a) : Lab57 prv d f i ⊕ (Fin (d j) ⊕ Fin (f j))→ID57 d f:=
  Sum.elim (tag57 i) (Sum.elim (fun r=>.inl ⟨j,r⟩) (fun r=>.inr ⟨j,r⟩))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem joinedInj57 (i j:Fin a) (ne:prv i≠i) (ji:j≠i) (jp:j≠prv i):
    Function.Injective (joined57 (d:=d) (f:=f) (prv:=prv) i j):=by
  rintro (x|x) (y|y) he
  · exact congrArg Sum.inl (tagInj57 i ne he)
  · rcases x with x|x|x <;> cases y <;>
      simp [joined57,tag57,Ne.symm ji,Ne.symm jp] at he
  · rcases y with y|y|y <;> cases x <;> simp [joined57,tag57,ji,jp] at he
  cases x <;> cases y <;> simp [joined57] at he ⊢ <;> grind

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def rows57 (b:ℕ) (i:Fin a) (s:Lab57 prv d f i) :=curve57 b (tag57 i s)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def space57 (prv:Fin a→Fin a) (d f:Fin a→ℕ) (b:ℕ) (i:Fin a):Submodule ℂ (Fin b→ℂ):=
  span ℂ (Set.range (rows57 (prv:=prv) (d:=d) (f:=f) b i))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem adjacent57 (i j:Fin a) (ne:prv i≠i) (ji:j≠i) (jp:j≠prv i)
    (sz:d i+d (prv i)+f i+d j+f j=b):
    space57 prv d f b i ⊔ space57 prv d f b j=⊤:=by
  let P:=Lab57 prv d f i ⊕ (Fin (d j) ⊕ Fin (f j))
  let key:P→ID57 d f:=joined57 i j
  have dim:Fintype.card P=b:=by simp only [P,Lab57,Fintype.card_sum,Fintype.card_fin];omega
  have ind:=system57 key (joinedInj57 i j ne ji jp) dim.le
  have all:=ind.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_pi,Fintype.card_fin];exact dim)
  apply top_unique
  rw [←all]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  rcases s with s|s|s
  · exact Submodule.mem_sup_left (show curve57 b (key (.inl s))∈space57 prv d f b i from
      Submodule.subset_span ⟨s,rfl⟩)
  · exact Submodule.mem_sup_right (show curve57 b (key (.inr (.inl s)))∈space57 prv d f b j from
      Submodule.subset_span ⟨.inl s,rfl⟩)
  exact Submodule.mem_sup_right (show curve57 b (key (.inr (.inr s)))∈space57 prv d f b j from
    Submodule.subset_span ⟨.inr (.inr s),rfl⟩)
end
end RectangularH3.U2Jan
end

/- DuetU2.GenericReceiver2 -/
section
/-!
# 核のベクトルもパラメータに依存する版、とクラメルの核ベクトル

`receiver_generic` では `ker F_i` に入れる係数の空間 `Wsp u` を固定していた。論文の構成（第8.45〜8.47節）では
`ker F_i = Ψ_i^{-1}(U_i ∩ U_{i+1})` は点の第二ベクトルに依存する。そこで

* 係数ベクトルの有限族 `wP u r : ι → MvPolynomial σ ℂ` と `cfP u r` を与え、
  `Σ_j wP_j yP_j = Σ_t cfP_t yP_t` が多項式として恒等的に成り立つとする（`receiver_generic2`）。
  各点 `x` では `Wsp_x u = span {wP u r (x)}`。
* そのような多項式の核ベクトルは、`n × (n+1)` 行列の余因子（クラメルの公式）で作れる（`cramer_kernel`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix


/- **クラメルの核ベクトル。** `n × (n+1)` 行列 `C` について `kv k = (-1)^k det(C から第 k 列を除く)` は
`C kv = 0` を満たす。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cramer_kernel {R : Type*} [CommRing R] {n : ℕ} (C : Matrix (Fin n) (Fin (n + 1)) R) :
    C.mulVec (fun k => (-1) ^ (k : ℕ) * det (C.submatrix id k.succAbove)) = 0 := by
  funext r
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => Fin.cases (C r j) (fun i' => C i' j) i
  have h0 : det A = 0 := by
    apply det_zero_of_row_eq (i := 0) (j := r.succ) (Fin.succ_ne_zero r).symm
    funext j; simp [A]
  rw [det_succ_row_zero] at h0
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← h0]
  refine sum_congr rfl (fun k _ => ?_)
  have : A.submatrix Fin.succ k.succAbove = C.submatrix id k.succAbove := by
    ext i j; simp [A]
  rw [this]
  simp [A]; ring

variable {σ : Type*}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- 多項式係数の `jvec`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def jvecQ (lc uo vsc : ι → ℂ) (yP : ι → Fin b → MvPolynomial σ ℂ) (u : ι)
    (wq : ι → MvPolynomial σ ℂ) : Fin b → MvPolynomial σ ℂ := fun i =>
  ∑ j, MvPolynomial.C (if j ≠ u ∧ lc j = lc u then (vsc j - vsc u) / (uo j - uo u) else 0) * wq j * yP j i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem evV_jvecQ (x : σ → ℂ) (lc uo vsc : ι → ℂ) (yP : ι → Fin b → MvPolynomial σ ℂ) (u : ι)
    (wq : ι → MvPolynomial σ ℂ) :
    evV x (jvecQ lc uo vsc yP u wq) =
      jvec lc uo vsc (fun t => evV x (yP t)) u (fun j => MvPolynomial.eval x (wq j)) := by
  funext i
  simp only [evV, jvecQ, jvec, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_apply]
  refine sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, evV, zero_mul]
  ring

/- 点 `x` での係数の空間。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def WspAt {nw : ι → ℕ} (wP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ) (x : σ → ℂ)
    (u : ι) : Submodule ℂ (ι → ℂ) :=
  span ℂ (Set.range fun r => fun j => MvPolynomial.eval x (wP u r j))

/- 受け手 `g` の多項式の列（係数も多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def recvColQ (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    {nw : ι → ℕ} (wP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ) {κ3 : Type*}
    (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a) :
    ((ι × Fin c) ⊕ (ι × Fin b) ⊕ κ3 ⊕ (Σ u : ι, Fin (nw u))) → Fin b × Fin c → MvPolynomial σ ℂ :=
  Sum.elim (fun tm => if blk tm.1 = g then tensP (yP tm.1) (euP tm.2) else 0)
    (Sum.elim (fun tj => if blk tj.1 = g ∨ nxt (blk tj.1) = g then tensP (euP tj.2) (zP tj.1) else 0)
    (Sum.elim (fun k => if g3 k = g then tensP (yP (t3i k)) (zP (t3i k)) else 0)
      (fun ur => if dst ur.1 = g then tensP (jvecQ lc uo vsc yP ur.1 (wP ur.1 ur.2)) (zP ur.1) else 0)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem recvColQ_span (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    {nw : ι → ℕ} (wP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ) {κ3 : Type*}
    (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a) (x : σ → ℂ) :
    span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g k (j, m))) =
    span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) (WspAt wP x)
      t3i g3 g) := by
  classical
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with ⟨t, m⟩ | ⟨t, j⟩ | k | ⟨u, r⟩
    · by_cases h : blk t = g
      · apply subset_span; left; left; left
        exact ⟨t, h, eu m, by funext j' m'; simp [recvColQ, h, eval_tensP, evV_euP]⟩
      · have : (fun (j : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g (Sum.inl (t, m)) (j, m'))) = 0 := by
          funext j' m'; simp [recvColQ, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : blk t = g ∨ nxt (blk t) = g
      · apply subset_span; left; left; right
        exact ⟨t, h, eu j, by funext j' m'; simp [recvColQ, h, eval_tensP, evV_euP]⟩
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g
              (Sum.inr (Sum.inl (t, j))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColQ, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : g3 k = g
      · apply subset_span; left; right
        exact ⟨k, h, by funext j' m'; simp [recvColQ, h, eval_tensP]⟩
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g
              (Sum.inr (Sum.inr (Sum.inl k))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColQ, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
    · by_cases h : dst u = g
      · apply subset_span; right
        refine ⟨u, h, fun j => MvPolynomial.eval x (wP u r j), subset_span ⟨r, rfl⟩, ?_⟩
        funext j' m'; simp only [recvColQ, Sum.elim_inr, h, if_true, eval_tensP, evV_jvecQ]
      · have : (fun (j' : Fin b) (m' : Fin c) =>
            MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g
              (Sum.inr (Sum.inr (Sum.inr ⟨u, r⟩))) (j', m'))) = 0 := by
          funext j' m'; simp [recvColQ, h]
        simp only [SetLike.mem_coe]; rw [this]; exact zero_mem _
  · rw [span_le]
    set S := span ℂ (Set.range fun k (j : Fin b) (m : Fin c) =>
      MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g k (j, m)))
    rintro _ (((⟨t, ht, γ, rfl⟩ | ⟨t, ht, β, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨u, hu, w, hw, rfl⟩)
    · refine tens_mem_of_right S _ (fun m => subset_span ⟨Sum.inl (t, m), ?_⟩) γ
      funext j' m'; simp [recvColQ, ht, eval_tensP, evV_euP]
    · refine tens_mem_of_left S _ (fun j => subset_span ⟨Sum.inr (Sum.inl (t, j)), ?_⟩) β
      funext j' m'; simp [recvColQ, ht, eval_tensP, evV_euP]
    · exact subset_span ⟨Sum.inr (Sum.inr (Sum.inl k)), by funext j' m'; simp [recvColQ, hk, eval_tensP]⟩
    · have hle : WspAt wP x u ≤ S.comap ((tensL1 (evV x (zP u))).comp
          (jvecL lc uo vsc (fun t => evV x (yP t)) u)) := by
        rw [WspAt, span_le]
        rintro _ ⟨r, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap]
        refine subset_span ⟨Sum.inr (Sum.inr (Sum.inr ⟨u, r⟩)), ?_⟩
        funext j' m'
        simp only [recvColQ, Sum.elim_inr, hu, if_true, eval_tensP, evV_jvecQ]; rfl
      exact hle hw

/- **係数もパラメータに依存する版。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem receiver_generic2 {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) (blk : ι → Fin a)
    (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (yP : ι → Fin b → MvPolynomial σ ℂ) (zP : ι → Fin c → MvPolynomial σ ℂ)
    (hdist : ∀ j u, j ≠ u → blk j = blk u → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u, blk j = blk u → lc j = lc u → dst j = dst u)
    {nw : ι → ℕ} (wP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ)
    (cfP : (u : ι) → Fin (nw u) → ι → MvPolynomial σ ℂ)
    (hWb : ∀ u r j, wP u r j ≠ 0 → blk j = blk u)
    (hcf : ∀ u r t, cfP u r t ≠ 0 → blk t = nxt (blk u))
    (hWk : ∀ u r i, ∑ j, wP u r j * yP j i = ∑ t, cfP u r t * yP t i)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → ι) (g3 : κ3 → Fin a)
    (hFpt : ∀ u, ∃ x : σ → ℂ, span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
      span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤)
    (hcpt : ∀ g, ∃ x : σ → ℂ, span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t))
      (fun t => evV x (zP t)) (WspAt wP x) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card ι) := by
  classical
  let FP : (ι ⊕ Fin a) → ((ι × Fin c) ⊕ (ι × Fin b) ⊕ κ3 ⊕ (Σ u : ι, Fin (nw u))) →
      Fin b × Fin c → MvPolynomial σ ℂ :=
    Sum.elim (fun u => Sum.elim (fun tm => if blk tm.1 = blk u ∨ blk tm.1 = nxt (blk u) then
        tensP (yP tm.1) (euP tm.2) else 0) (fun _ => 0))
      (fun g => recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g)
  -- `F_i` の条件は `fColP` と同じ形
  have hu : ∀ u x, span ℂ (Set.range fun k r => MvPolynomial.eval x (FP (Sum.inl u) k r)) = ⊤ ↔
      span ℂ ((fun t => evV x (yP t)) '' {j | blk j = blk u}) ⊔
        span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)}) = ⊤ := by
    intro u x
    let Wd : ι → Submodule ℂ (ι → ℂ) := fun _ => ⊥
    have hk := (span_curry_top (fun k r =>
      MvPolynomial.eval x (fColP (b := b) (c := c) (κ3 := κ3) blk nxt yP Wd u k r))).trans
      (fColP_span hc blk nxt yP Wd u x)
    rw [← hk]
    -- 列の添字を取り替える（どちらも `ι × Fin c` の部分だけが効く）
    constructor
    · intro h
      rw [eq_top_iff, ← h, span_le]
      rintro _ ⟨k, rfl⟩
      rcases k with tm | k
      · exact subset_span ⟨Sum.inl tm, rfl⟩
      · simp only [SetLike.mem_coe]
        have : (fun r => MvPolynomial.eval x (FP (Sum.inl u) (Sum.inr k) r)) = 0 := by
          funext r; simp [FP]
        rw [this]; exact zero_mem _
    · intro h
      rw [eq_top_iff, ← h, span_le]
      rintro _ ⟨k, rfl⟩
      rcases k with tm | k
      · exact subset_span ⟨Sum.inl tm, rfl⟩
      · simp only [SetLike.mem_coe]
        have : (fun r => MvPolynomial.eval x (fColP (b := b) (c := c) (κ3 := κ3) blk nxt yP Wd u
            (Sum.inr k) r)) = 0 := by
          funext r; simp [fColP]
        rw [this]; exact zero_mem _
  have hg : ∀ g x, span ℂ (Set.range fun k r => MvPolynomial.eval x (FP (Sum.inr g) k r)) = ⊤ ↔
      span ℂ (recvSet blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t))
        (WspAt wP x) t3i g3 g) = ⊤ :=
    fun g x => by
      have h1 := span_curry_top (fun k r => MvPolynomial.eval x (recvColQ blk nxt lc uo vsc dst yP zP wP t3i g3 g k r))
      rw [recvColQ_span blk nxt lc uo vsc dst yP zP wP t3i g3 g x] at h1
      exact h1
  obtain ⟨x, hx⟩ := exists_common_span_top univ FP (fun i _ => by
    rcases i with u | g
    · obtain ⟨x, hx⟩ := hFpt u
      exact ⟨x, (hu u x).mpr hx⟩
    · obtain ⟨x, hx⟩ := hcpt g
      exact ⟨x, (hg g x).mpr hx⟩)
  refine receiver_yz hN blk nxt lc uo vsc dst (fun t => evV x (yP t)) (fun t => evV x (zP t)) hdist hdst
    (fun u => (hu u x).mp (hx (Sum.inl u) (mem_univ _)))
    (WspAt wP x) (fun u w hw => ?_) (fun u w hw => ?_) t3i g3
    (fun g => (hg g x).mp (hx (Sum.inr g) (mem_univ _)))
  · -- 台の条件
    intro j hwj
    by_contra hb
    let Z : Submodule ℂ (ι → ℂ) := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j)
    have hle : WspAt wP x u ≤ Z := by
      rw [WspAt, span_le]; rintro _ ⟨r, rfl⟩
      simp only [SetLike.mem_coe, Z, LinearMap.mem_ker, LinearMap.proj_apply]
      by_cases h0 : wP u r j = 0
      · simp [h0]
      · exact absurd (hWb u r j h0) hb
    exact hwj (hle hw)
  · -- 核の条件
    have hle : WspAt wP x u ≤ (span ℂ ((fun t => evV x (yP t)) '' {t | blk t = nxt (blk u)})).comap
        (Fintype.linearCombination ℂ (fun j => evV x (yP j))) := by
      rw [WspAt, span_le]; rintro _ ⟨r, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, Fintype.linearCombination_apply]
      have : ∑ j, MvPolynomial.eval x (wP u r j) • evV x (yP j) =
          ∑ t, MvPolynomial.eval x (cfP u r t) • evV x (yP t) := by
        funext i
        have := congrArg (MvPolynomial.eval x) (hWk u r i)
        simpa [evV, Finset.sum_apply, map_sum] using this
      rw [this]
      refine sum_mem (fun t _ => ?_)
      by_cases h : cfP u r t = 0
      · simp [h]
      · exact smul_mem _ _ (subset_span ⟨t, hcf u r t h, rfl⟩)
    have := hle hw
    simpa [Fintype.linearCombination_apply] using this

end RectangularH3.DuetU2
end

/- DuetU2.IntBasis -/
section
/-!
# 第8.44節 交わりの基底によるパラメータ表示

第8.44節では第二空間に部分空間 `U_i`（`dim M_i`）を取り、隣り合う `U_i ∩ U_{i+1}` を指定する。
ここではこれを多項式で表す。各辺 `i`（番号 `i` と `nxt i` の間）に交わりの基底 `X_{i,r}`（`r < d_i`）、
各番号に自由なベクトル `F_{i,s}`（`s < f_i`）を変数として取り、番号 `i` の点 `M_i = d_i + d_{prv i} + f_i` 個の
第二ベクトルを、基底 `(X_i, X_{prv i}, F_i)` の一般の係数行列 `C_i` による結合とする：

  `y_t = Σ_k (C_i)_{t k} basis_k`。

すると `ker F_i` に入る係数ベクトルは余因子で多項式として書ける：
`w^r = det(C_{nxt i}) · adj(C_i)_{(X_i,r), ·}`、`Σ_t w^r_t y_t = det C_i det C_{nxt i} X_{i,r}`
`= Σ_t det(C_i) adj(C_{nxt i})_{(X_i,r), t} y_t`（`kernel_identity`）。
これを `receiver_generic2` に入れると、各受け手の条件をそれぞれ一点で示せばよい（`intbasis_generic`）。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Submodule


variable {a b : ℕ} (prv : Fin a → Fin a) (d f : Fin a → ℕ)

/- 番号 `i` の点のラベル：`X_i`、`X_{prv i}`、`F_i`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Lab (i : Fin a) := Fin (d i) ⊕ Fin (d (prv i)) ⊕ Fin (f i)

/- 変数：`X` の成分、`F` の成分、係数行列の成分。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev IBVar (b : ℕ) := (Σ i : Fin a, Fin (d i) × Fin b) ⊕ (Σ i : Fin a, Fin (f i) × Fin b) ⊕
  (Σ i : Fin a, Lab prv d f i × Lab prv d f i)

/- 点：番号とラベルの組。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev IBPt := Σ i : Fin a, Lab prv d f i

variable {prv d f}

/- 交わりの基底ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Xv (i : Fin a) (r : Fin (d i)) : Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  fun m => MvPolynomial.X (Sum.inl ⟨i, (r, m)⟩)

/- 自由なベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Fv (i : Fin a) (s : Fin (f i)) : Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  fun m => MvPolynomial.X (Sum.inr (Sum.inl ⟨i, (s, m)⟩))

/- 番号 `i` の基底。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def basisv (i : Fin a) : Lab prv d f i → Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  Sum.elim (Xv i) (Sum.elim (Xv (prv i)) (Fv i))

/- 係数行列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Cm (i : Fin a) : Matrix (Lab prv d f i) (Lab prv d f i) (MvPolynomial (IBVar prv d f b) ℂ) :=
  fun k k' => MvPolynomial.X (Sum.inr (Sum.inr ⟨i, (k, k')⟩))

/- 点の第二ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def ibY (t : IBPt prv d f) : Fin b → MvPolynomial (IBVar prv d f b) ℂ :=
  fun m => ∑ k, Cm t.1 t.2 k * basisv t.1 k m

/- `ker F_i` の係数ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def wv (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1)) :
    IBPt prv d f → MvPolynomial (IBVar prv d f b) ℂ := fun t =>
  if h : t.1 = u.1 then (Cm (b := b) (nxt u.1)).det * adjugate (Cm (b := b) u.1) (Sum.inl r) (h ▸ t.2) else 0

/- 次の番号のラベル（`X_i` は `nxt i` では `X_{prv (nxt i)}`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def labNext {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (i : Fin a) (r : Fin (d i)) : Lab prv d f (nxt i) :=
  Sum.inr (Sum.inl (Fin.cast (by rw [hpn i]) r))

/- 右辺の係数ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def cfv {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1)) :
    IBPt prv d f → MvPolynomial (IBVar prv d f b) ℂ := fun t =>
  if h : t.1 = nxt u.1 then
    (Cm (b := b) u.1).det * adjugate (Cm (b := b) (nxt u.1)) (labNext hpn u.1 r) (h ▸ t.2) else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Xv_cast (j i : Fin a) (h : j = i) (r : Fin (d i)) :
    Xv (b := b) (f := f) (prv := prv) j (Fin.cast (by rw [h]) r) = Xv i r := by
  subst h; rfl

/- 余因子の恒等式：`Σ_k adj(C)_{l k} Σ_{k'} C_{k k'} B_{k'} = det C · B_l`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem adj_sum {L R : Type*} [Fintype L] [DecidableEq L] [CommRing R]
    (C : Matrix L L R) (B : L → R) (l : L) :
    ∑ k, adjugate C l k * ∑ k', C k k' * B k' = C.det * B l := by
  have h := congrFun (congrFun (adjugate_mul C) l)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h]
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wv_self (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1)) (k : Lab prv d f u.1) :
    wv (b := b) nxt u r ⟨u.1, k⟩ = (Cm (b := b) (nxt u.1)).det * adjugate (Cm (b := b) u.1) (Sum.inl r) k := by
  simp [wv]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cfv_self {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1))
    (k : Lab prv d f (nxt u.1)) :
    cfv (b := b) hpn u r ⟨nxt u.1, k⟩ =
      (Cm (b := b) u.1).det * adjugate (Cm (b := b) (nxt u.1)) (labNext hpn u.1 r) k := by
  simp [cfv]

/- **核の恒等式。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem kernel_identity {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1)) (m : Fin b) :
    ∑ t, wv nxt u r t * ibY t m = ∑ t, cfv (b := b) hpn u r t * ibY t m := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  rw [sum_eq_single u.1 (fun j _ hj => by simp [wv, hj]) (by simp)]
  rw [sum_eq_single (nxt u.1) (fun j _ hj => by simp [cfv, hj]) (by simp)]
  simp_rw [wv_self, cfv_self, ibY, mul_assoc]
  rw [← mul_sum, ← mul_sum, adj_sum, adj_sum]
  simp only [basisv, labNext, Sum.elim_inl, Sum.elim_inr]
  rw [Xv_cast _ _ (hpn u.1)]
  ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wv_supp (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1)) (t : IBPt prv d f) :
    wv (b := b) nxt u r t ≠ 0 → t.1 = u.1 := by
  intro h; by_contra h'; exact h (by simp [wv, h'])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cfv_supp {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1)) (t : IBPt prv d f) :
    cfv (b := b) hpn u r t ≠ 0 → t.1 = nxt u.1 := by
  intro h; by_contra h'; exact h (by simp [cfv, h'])

/- **交わりの基底によるパラメータ表示での同時選択。** 各 `u` の `F_i` の全射性と各受け手の条件が、
それぞれパラメータのどこか一点で成り立てば `S_r`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem intbasis_generic {c N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) {nxt : Fin a → Fin a}
    (hpn : ∀ i, prv (nxt i) = i)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (zP : IBPt prv d f → Fin c → MvPolynomial (IBVar prv d f b) ℂ)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hFpt : ∀ u : IBPt prv d f, ∃ x : IBVar prv d f b → ℂ,
      span ℂ ((fun t => evV x (ibY (b := b) t)) '' {j : IBPt prv d f | j.1 = u.1}) ⊔
      span ℂ ((fun t => evV x (ibY (b := b) t)) '' {t : IBPt prv d f | t.1 = nxt u.1}) = ⊤)
    (hcpt : ∀ g, ∃ x : IBVar prv d f b → ℂ, span ℂ (recvSet Sigma.fst nxt lc uo vsc dst (fun t => evV x (ibY (b := b) t))
      (fun t => evV x (zP t)) (WspAt (nw := fun u => d u.1) (wv nxt) x) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)) :=
  receiver_generic2 hN hc Sigma.fst nxt lc uo vsc dst ibY zP hdist hdst
    (nw := fun u => d u.1) (wv nxt) (cfv hpn) (fun u r t h => wv_supp nxt u r t h)
    (fun u r t h => cfv_supp hpn u r t h) (fun u r m => kernel_identity hpn u r m) t3i g3 hFpt hcpt

end RectangularH3.DuetU2
end

/- DuetU2.IntBasisPoint -/
section
/-!
# 交わりの基底のパラメータ表示を一点で評価する

点 `x` で係数行列 `C_i(x)` が正則なとき：
* 番号 `i` の点の第二ベクトルの張る空間は基底 `(X_i, X_{prv i}, F_i)(x)` の張る空間（`span_block_eq`）。
* `F_i` の全射性は、`i` と `nxt i` の基底が全体を張ることから従う（`hF_of_basis`）。
* 基底が一次独立なら、番号 `i` に台をもつ係数 `w` で `Σ_t w_t y_t ∈ span X_i(x)` となるものは、全て
  `ker F_i` の係数の空間 `WspAt` に入る（`mem_WspAt`）。すなわち `J` の列に使える係数は
  「結合が `U_i ∩ U_{nxt i}` に入る係数」そのものである。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Submodule


variable {a b : ℕ} {prv : Fin a → Fin a} {d f : Fin a → ℕ}

/- 評価した係数行列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def CmE (x : IBVar prv d f b → ℂ) (i : Fin a) : Matrix (Lab prv d f i) (Lab prv d f i) ℂ :=
  (Cm (b := b) i).map (MvPolynomial.eval x)

/- 評価した基底。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def basisE (x : IBVar prv d f b → ℂ) (i : Fin a) (k : Lab prv d f i) : Fin b → ℂ :=
  evV x (basisv i k)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem evV_ibY (x : IBVar prv d f b → ℂ) (t : IBPt prv d f) :
    evV x (ibY t) = ∑ k, CmE x t.1 t.2 k • basisE x t.1 k := by
  funext m
  simp [evV, ibY, CmE, basisE, Finset.sum_apply, map_sum]

/- 番号 `i` の点の第二ベクトルの張る空間。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem span_block_eq (x : IBVar prv d f b → ℂ) (i : Fin a) (hdet : (CmE x i).det ≠ 0) :
    span ℂ ((fun t => evV x (ibY t)) '' {t : IBPt prv d f | t.1 = i}) =
      span ℂ (Set.range (basisE x i)) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨t, ht, rfl⟩
    show evV x (ibY t) ∈ _
    rw [evV_ibY]
    exact sum_mem (fun k _ => smul_mem _ _ (subset_span (by
      obtain ⟨j, l⟩ := t
      change j = i at ht
      subst ht
      exact ⟨k, rfl⟩)))
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    -- `basis_k = det⁻¹ Σ_t adj(C)_{k t} y_t`
    set A := CmE x i
    have hsum : ∑ t, A.adjugate k t • evV x (ibY (b := b) ⟨i, t⟩) = A.det • basisE x i k := by
      funext m
      simp only [evV_ibY, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact adj_sum A (fun k' => basisE x i k' m) k
    have : basisE x i k = A.det⁻¹ • ∑ t, A.adjugate k t • evV x (ibY (b := b) ⟨i, t⟩) := by
      rw [hsum, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    rw [this]
    exact smul_mem _ _ (sum_mem (fun t _ => smul_mem _ _ (subset_span ⟨⟨i, t⟩, rfl, rfl⟩)))

/- **`F_i` の全射性を基底から。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem hF_of_basis (x : IBVar prv d f b → ℂ) (nxt : Fin a → Fin a) (i : Fin a)
    (hdi : (CmE x i).det ≠ 0) (hdn : (CmE x (nxt i)).det ≠ 0)
    (hspan : span ℂ (Set.range (basisE x i)) ⊔ span ℂ (Set.range (basisE x (nxt i))) = ⊤) :
    span ℂ ((fun t => evV x (ibY (b := b) t)) '' {j : IBPt prv d f | j.1 = i}) ⊔
      span ℂ ((fun t => evV x (ibY (b := b) t)) '' {t : IBPt prv d f | t.1 = nxt i}) = ⊤ := by
  rw [span_block_eq x i hdi, span_block_eq x (nxt i) hdn]; exact hspan

/- 評価した `ker F_i` の係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eval_wv (x : IBVar prv d f b → ℂ) (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1))
    (k : Lab prv d f u.1) :
    MvPolynomial.eval x (wv (b := b) nxt u r ⟨u.1, k⟩) =
      (CmE x (nxt u.1)).det * (CmE x u.1).adjugate (Sum.inl r) k := by
  rw [wv_self, map_mul, RingHom.map_det]
  have := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval x) (Cm (b := b) u.1)) (Sum.inl r)) k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
  rw [this]; rfl

/- **`J` の列に使える係数。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mem_WspAt (x : IBVar prv d f b → ℂ) (nxt : Fin a → Fin a) (u : IBPt prv d f)
    (hdi : (CmE x u.1).det ≠ 0) (hdn : (CmE x (nxt u.1)).det ≠ 0)
    (hli : LinearIndependent ℂ (basisE x u.1))
    (w : IBPt prv d f → ℂ) (hw0 : ∀ t : IBPt prv d f, t.1 ≠ u.1 → w t = 0)
    (hX : ∑ t, w t • evV x (ibY (b := b) t) ∈ span ℂ (Set.range fun r => basisE x u.1 (Sum.inl r))) :
    w ∈ WspAt (nw := fun u => d u.1) (wv (b := b) nxt) x u := by
  classical
  obtain ⟨i, l⟩ := u
  simp only at hdi hdn hli hw0 hX ⊢
  let wk : Lab prv d f i → ℂ := fun k => w ⟨i, k⟩
  have hsum : ∑ t, w t • evV x (ibY (b := b) t) = ∑ k, wk k • evV x (ibY (b := b) ⟨i, k⟩) := by
    rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => by simp [hw0 ⟨j, _⟩ hj]) (by simp)]
  rw [hsum] at hX
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  have h1 : ∑ k, wk k • evV x (ibY (b := b) ⟨i, k⟩) =
      ∑ k', (∑ k, wk k * CmE x i k k') • basisE x i k' := by
    simp_rw [evV_ibY, smul_sum, smul_smul, sum_smul]
    rw [Finset.sum_comm]
  have h2 : ∑ r, c r • basisE x i (Sum.inl r) = ∑ k', (Sum.elim c 0 k' : ℂ) • basisE x i k' := by
    rw [Fintype.sum_sum_type]; simp
  have hcoef : ∀ k', ∑ k, wk k * CmE x i k k' = (Sum.elim c 0 k' : ℂ) := by
    intro k'
    have hg : ∑ k', (∑ k, wk k * CmE x i k k' - Sum.elim c 0 k') • basisE x i k' = 0 := by
      simp_rw [sub_smul]
      rw [sum_sub_distrib, ← h1, ← h2, hc, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hg k')
  have hwk : ∀ k, (CmE x i).det * wk k = ∑ r, c r * (CmE x i).adjugate (Sum.inl r) k := by
    intro k
    have h3 : ∀ k'', ∑ k', CmE x i k'' k' * (CmE x i).adjugate k' k =
        if k'' = k then (CmE x i).det else 0 := by
      intro k''
      have := congrFun (congrFun (mul_adjugate (CmE x i)) k'') k
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have e1 : ∑ k', (∑ k'', wk k'' * CmE x i k'' k') * (CmE x i).adjugate k' k =
        (CmE x i).det * wk k := by
      simp_rw [sum_mul, mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum, h3]
      simp [mul_comm]
    rw [← e1]
    simp_rw [hcoef]
    rw [Fintype.sum_sum_type]; simp
  have hdecomp : w = ∑ r, (c r / ((CmE x i).det * (CmE x (nxt i)).det)) •
      (fun t => MvPolynomial.eval x (wv (b := b) nxt ⟨i, l⟩ r t)) := by
    funext t
    obtain ⟨j, k⟩ := t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst hj
      simp_rw [show ∀ r, MvPolynomial.eval x (wv (b := b) nxt ⟨j, l⟩ r ⟨j, k⟩) =
          (CmE x (nxt j)).det * (CmE x j).adjugate (Sum.inl r) k from fun r => eval_wv x nxt ⟨j, l⟩ r k]
      have e2 : ∑ r, c r / ((CmE x j).det * (CmE x (nxt j)).det) *
          ((CmE x (nxt j)).det * (CmE x j).adjugate (Sum.inl r) k) =
          (∑ r, c r * (CmE x j).adjugate (Sum.inl r) k) / (CmE x j).det := by
        rw [div_eq_mul_inv, Finset.sum_mul]; refine sum_congr rfl (fun r _ => ?_); field_simp
      rw [e2, ← hwk k]
      field_simp
      rfl
    · rw [hw0 ⟨j, k⟩ hj]
      symm
      refine sum_eq_zero (fun r _ => ?_)
      simp [wv, hj]
  rw [hdecomp]
  exact sum_mem (fun r _ => smul_mem _ _ (subset_span ⟨r, rfl⟩))

end RectangularH3.DuetU2
end

/- DuetU2.GroupMatrix -/
section
/-!
# 一つの組の商データを実現する行列（第8.47節の基本形）

組の点 `p` 個に、補題8.5 が要求する係数の空間 `W_A`（`d` 次元、行列 `Bw` の行で張る）を
`ker F_i` の組への制限として実現したい。正則な `p × p` 行列 `G = [R | Kb]`（`Bw R = I`、`Kb` は `ker Bw` の基底）を
係数行列の組の部分に置けば、`W_A` の元 `w` は `wᵀ G` が後ろの `p - d` 列で零になる（`group_matrix`）。
すなわち組の点の第二ベクトルの結合 `Σ w_t y_t` は前の `d` 個の基底（交わり `X_i`）に入り、
`W_A ⊆ ker F_i`。さらに `G` は正則なので、組の点の商での像 `P y_t` は任意に指定できる。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

/- **組の行列。** 階数 `d` の `d × (d + e)` 行列 `Bw` について、正則な `G` で `Bw G` の後ろ `e` 列が零のものがある。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem group_matrix {d e : ℕ} (Bw : Matrix (Fin d) (Fin (d + e)) ℂ)
    (hsurj : Function.Surjective Bw.mulVec)
    (hker : finrank ℂ (LinearMap.ker (Matrix.mulVecLin Bw)) = e) :
    ∃ G : Matrix (Fin (d + e)) (Fin (d + e)) ℂ, G.det ≠ 0 ∧
      ∀ (r : Fin d) (k : Fin e), (Bw * G) r (Fin.natAdd d k) = 0 := by
  classical
  -- 右逆の列
  choose Rv hRv using fun r : Fin d => hsurj (eu r)
  -- 核の基底
  set Kr := LinearMap.ker (Matrix.mulVecLin Bw)
  let bK : Basis (Fin e) ℂ Kr := (Module.finBasis ℂ Kr).reindex (finCongr hker)
  let col : Fin (d + e) → Fin (d + e) → ℂ := Fin.append (fun r => Rv r) (fun k => (bK k : Fin (d + e) → ℂ))
  let G : Matrix (Fin (d + e)) (Fin (d + e)) ℂ := Matrix.of fun i j => col j i
  have hcolL : ∀ r, col (Fin.castAdd e r) = Rv r := fun r => by simp [col, Fin.append_left]
  have hcolR : ∀ k, col (Fin.natAdd d k) = (bK k : Fin (d + e) → ℂ) := fun k => by
    simp [col, Fin.append_right]
  have hBK : ∀ k, Bw.mulVec (bK k : Fin (d + e) → ℂ) = 0 := fun k => (bK k).2
  refine ⟨G, ?_, ?_⟩
  · -- 列が一次独立
    intro hdet0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    apply hc0
    -- `Bw` を掛けて前半の係数が零
    have hGc : ∑ j, c j • col j = 0 := by
      funext i
      have := congrFun hc i
      simpa [G, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using this
    rw [Fin.sum_univ_add] at hGc
    simp only [hcolL, hcolR] at hGc
    have h1 : ∀ r, c (Fin.castAdd e r) = 0 := by
      intro r
      have := congrArg Bw.mulVec hGc
      rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_zero] at this
      simp only [Matrix.mulVec_smul, hRv, hBK, smul_zero, sum_const_zero, add_zero] at this
      have := congrFun this r
      simpa [Finset.sum_apply, eu] using this
    simp only [h1, zero_smul, sum_const_zero, zero_add] at hGc
    have h2 : ∀ k, c (Fin.natAdd d k) = 0 := by
      have hli := bK.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      apply hli
      apply Subtype.ext
      simpa [Submodule.coe_sum] using hGc
    funext j
    refine Fin.addCases (fun r => ?_) (fun k => ?_) j
    · exact h1 r
    · exact h2 k
  · intro r k
    have := congrFun (hBK k) r
    simp only [Matrix.mul_apply, G, Matrix.of_apply, hcolR]
    simpa [Matrix.mulVec, dotProduct] using this

end RectangularH3.DuetU2
end

/- DuetU2.IntBasisZ -/
section
/-!
# 第三因子も受け手ごとに自由にした、具体的な条件への書き換え

`intbasis_generic` では第三ベクトル `z_t` を交わりの基底の変数の多項式として固定していた。
ここでは変数に `z_t` の成分を加え（`ZVar`）、第三ベクトルも点ごとに自由に動かす。
その上で、各受け手の条件を**多項式を使わない具体的な線形代数**の条件に書き換える（`intbasis_concrete`）：

* 各 `u` について、具体的な交わりの基底 `X`、自由なベクトル `F`、正則な係数行列 `C` で
  番号 `u.1` と `nxt u.1` の基底が全体を張るものがある（`F_i` の全射）。
* 各受け手 `g` について、具体的な `X, F, C, z` で、行き先が `g` の点 `u` の番号の係数行列が正則・基底が独立であり、
  `J` の列の係数を「番号 `u.1` に台をもち結合が `span X_{u.1}` に入る係数」全体として、受け手の集合が全体を張る。

これらから `S_r`（`ComplexSpanD`）。受け手ごとにパラメータの点は別々に選んでよい（第8.44節の同時選択）。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Submodule


variable {a b c : ℕ} {prv : Fin a → Fin a} {d f : Fin a → ℕ}

/- 変数：交わりの基底のパラメータと第三ベクトルの成分。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev ZVar (prv : Fin a → Fin a) (d f : Fin a → ℕ) (b c : ℕ) :=
  IBVar prv d f b ⊕ (IBPt prv d f × Fin c)

/- 第二ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def yZ (t : IBPt prv d f) : Fin b → MvPolynomial (ZVar prv d f b c) ℂ :=
  fun m => MvPolynomial.rename Sum.inl (ibY t m)

/- 第三ベクトル（自由な変数）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def zZ (t : IBPt prv d f) : Fin c → MvPolynomial (ZVar prv d f b c) ℂ :=
  fun m => MvPolynomial.X (Sum.inr (t, m))

/- `ker F_i` の係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def wZ (nxt : Fin a → Fin a) (u : IBPt prv d f) (r : Fin (d u.1)) :
    IBPt prv d f → MvPolynomial (ZVar prv d f b c) ℂ :=
  fun t => MvPolynomial.rename Sum.inl (wv (b := b) nxt u r t)

/- 右辺の係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def cZ {nxt : Fin a → Fin a} (hpn : ∀ i, prv (nxt i) = i) (u : IBPt prv d f) (r : Fin (d u.1)) :
    IBPt prv d f → MvPolynomial (ZVar prv d f b c) ℂ :=
  fun t => MvPolynomial.rename Sum.inl (cfv (b := b) hpn u r t)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem evV_yZ (x : ZVar prv d f b c → ℂ) (t : IBPt prv d f) :
    evV x (yZ (c := c) t) = evV (x ∘ Sum.inl) (ibY (b := b) t) := by
  funext m; simp [evV, yZ, MvPolynomial.eval_rename]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem WspAt_wZ (x : ZVar prv d f b c → ℂ) (nxt : Fin a → Fin a) (u : IBPt prv d f) :
    WspAt (nw := fun u => d u.1) (wZ (b := b) (c := c) nxt) x u =
      WspAt (nw := fun u => d u.1) (wv (b := b) nxt) (x ∘ Sum.inl) u := by
  simp [WspAt, wZ, MvPolynomial.eval_rename]

/- **第三因子も自由にした同時選択。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem intbasisZ_generic {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) {nxt : Fin a → Fin a}
    (hpn : ∀ i, prv (nxt i) = i)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hFpt : ∀ u : IBPt prv d f, ∃ x : ZVar prv d f b c → ℂ,
      span ℂ ((fun t => evV x (yZ (c := c) t)) '' {j : IBPt prv d f | j.1 = u.1}) ⊔
      span ℂ ((fun t => evV x (yZ (c := c) t)) '' {t : IBPt prv d f | t.1 = nxt u.1}) = ⊤)
    (hcpt : ∀ g, ∃ x : ZVar prv d f b c → ℂ, span ℂ (recvSet Sigma.fst nxt lc uo vsc dst
      (fun t => evV x (yZ (c := c) t)) (fun t => evV x (zZ (b := b) t))
      (WspAt (nw := fun u => d u.1) (wZ (b := b) (c := c) nxt) x) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)) := by
  refine receiver_generic2 hN hc Sigma.fst nxt lc uo vsc dst yZ zZ hdist hdst
    (nw := fun u => d u.1) (wZ nxt) (cZ hpn) (fun u r t h => ?_) (fun u r t h => ?_)
    (fun u r m => ?_) t3i g3 hFpt hcpt
  · apply wv_supp (b := b) nxt u r t
    intro h0; apply h; unfold wZ; rw [h0, map_zero]
  · apply cfv_supp (b := b) hpn u r t
    intro h0; apply h; unfold cZ; rw [h0, map_zero]
  · simp only [wZ, cZ, yZ, ← map_mul, ← map_sum, kernel_identity hpn u r m]

/-! ### 具体的な点 -/

/- 番号 `i` の具体的な基底。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def bC (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ) (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ)
    (i : Fin a) : Lab prv d f i → Fin b → ℂ :=
  Sum.elim (Xc i) (Sum.elim (Xc (prv i)) (Fc i))

/- 具体的な第二ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def yC (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ) (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ)
    (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ) (t : IBPt prv d f) : Fin b → ℂ :=
  ∑ k, Cc t.1 t.2 k • bC Xc Fc t.1 k

/- 具体的な点。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ptZ (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ) (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ)
    (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ) (zc : IBPt prv d f → Fin c → ℂ) :
    ZVar prv d f b c → ℂ :=
  Sum.elim (Sum.elim (fun v => Xc v.1 v.2.1 v.2.2)
    (Sum.elim (fun v => Fc v.1 v.2.1 v.2.2) (fun v => Cc v.1 v.2.1 v.2.2)))
    (fun v => zc v.1 v.2)

section
variable (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ) (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ)
    (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ) (zc : IBPt prv d f → Fin c → ℂ)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem CmE_ptZ (i : Fin a) : CmE (ptZ Xc Fc Cc zc ∘ Sum.inl) i = Cc i := by
  ext k k'; simp [CmE, Cm, ptZ]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem basisE_ptZ (i : Fin a) : basisE (ptZ Xc Fc Cc zc ∘ Sum.inl) i = bC Xc Fc i := by
  funext k m
  rcases k with r | r | s <;> simp [basisE, basisv, Xv, Fv, bC, ptZ, evV]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem evV_ibY_ptZ (t : IBPt prv d f) :
    evV (ptZ Xc Fc Cc zc ∘ Sum.inl) (ibY (b := b) t) = yC Xc Fc Cc t := by
  rw [evV_ibY, CmE_ptZ, basisE_ptZ]; rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem evV_yZ_ptZ (t : IBPt prv d f) :
    evV (ptZ Xc Fc Cc zc) (yZ (c := c) t) = yC Xc Fc Cc t := by
  rw [evV_yZ, evV_ibY_ptZ]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem evV_zZ_ptZ (t : IBPt prv d f) : evV (ptZ Xc Fc Cc zc) (zZ (b := b) t) = zc t := by
  funext m; simp [evV, zZ, ptZ]

end

/- 具体的な `J` の係数の空間：番号 `i` に台をもち、第二ベクトルの結合が `span X` に入る係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def WspC {n : ℕ} (y : IBPt prv d f → Fin b → ℂ) (Xi : Fin n → Fin b → ℂ) (i : Fin a) :
    Submodule ℂ (IBPt prv d f → ℂ) where
  carrier := {w | (∀ t : IBPt prv d f, t.1 ≠ i → w t = 0) ∧ ∑ t, w t • y t ∈ span ℂ (Set.range Xi)}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro w w' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun t ht => by simp [h1 t ht, h1' t ht], ?_⟩
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
    exact add_mem h2 h2'
  smul_mem' := by
    rintro s w ⟨h1, h2⟩
    refine ⟨fun t ht => by simp [h1 t ht], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← smul_sum]
    exact smul_mem _ _ h2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem recvSet_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (blk : ι → Fin a) (nxt : Fin a → Fin a) (lc uo vsc : ι → ℂ)
    (dst : ι → Fin a) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (W W' : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (hW : ∀ u, dst u = g → W' u ≤ W u) :
    recvSet blk nxt lc uo vsc dst y z W' t3i g3 g ⊆ recvSet blk nxt lc uo vsc dst y z W t3i g3 g := by
  rintro x (((h | h) | h) | ⟨u, hu, w, hw, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨u, hu, w, hW u hu hw, rfl⟩

/- **具体的な受け手の条件から `S_r`。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem intbasis_concrete {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) {nxt : Fin a → Fin a}
    (hpn : ∀ i, prv (nxt i) = i)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hFc : ∀ u : IBPt prv d f, ∃ (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ)
      (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ) (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ),
      (Cc u.1).det ≠ 0 ∧ (Cc (nxt u.1)).det ≠ 0 ∧
      span ℂ (Set.range (bC (prv := prv) Xc Fc u.1)) ⊔ span ℂ (Set.range (bC (prv := prv) Xc Fc (nxt u.1))) = ⊤)
    (hcc : ∀ g, ∃ (Xc : (i : Fin a) → Fin (d i) → Fin b → ℂ)
      (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ) (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ)
      (zc : IBPt prv d f → Fin c → ℂ),
      (∀ u : IBPt prv d f, dst u = g → (Cc u.1).det ≠ 0 ∧ (Cc (nxt u.1)).det ≠ 0 ∧
        LinearIndependent ℂ (bC (prv := prv) Xc Fc u.1)) ∧
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst (yC Xc Fc Cc) zc
        (fun u => WspC (yC Xc Fc Cc) (Xc u.1) u.1) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)) := by
  refine intbasisZ_generic hN hc hpn lc uo vsc dst hdist hdst t3i g3 (fun u => ?_) (fun g => ?_)
  · obtain ⟨Xc, Fc, Cc, h1, h2, h3⟩ := hFc u
    refine ⟨ptZ Xc Fc Cc (fun _ _ => 0), ?_⟩
    simp_rw [evV_yZ]
    refine hF_of_basis _ nxt u.1 (by rwa [CmE_ptZ]) (by rwa [CmE_ptZ]) ?_
    rw [basisE_ptZ, basisE_ptZ]; exact h3
  · obtain ⟨Xc, Fc, Cc, zc, hreg, hsp⟩ := hcc g
    refine ⟨ptZ Xc Fc Cc zc, ?_⟩
    have hy : (fun t => evV (ptZ Xc Fc Cc zc) (yZ (c := c) t)) = yC Xc Fc Cc :=
      funext (evV_yZ_ptZ Xc Fc Cc zc)
    have hz : (fun t => evV (ptZ Xc Fc Cc zc) (zZ (b := b) t)) = zc :=
      funext (evV_zZ_ptZ Xc Fc Cc zc)
    rw [hy, hz, eq_top_iff, ← hsp]
    apply span_mono
    apply recvSet_mono
    intro u hu w ⟨hw0, hwX⟩
    obtain ⟨h1, h2, h3⟩ := hreg u hu
    rw [WspAt_wZ]
    refine mem_WspAt _ nxt u (by rwa [CmE_ptZ]) (by rwa [CmE_ptZ]) (by rwa [basisE_ptZ]) w hw0 ?_
    simp_rw [evV_ibY_ptZ, basisE_ptZ]
    exact hwX

end RectangularH3.DuetU2
end

/- DuetU2.Rado -/
section
/-!
# 補題6.24（独立な代表元）

有限次元空間の部分空間 `U_i`（`i ∈ ι`、有限）について、各部分集合 `I` で `dim U(I) ≥ |I|`
（`U(I) = Σ_{i ∈ I} U_i`）なら、各 `U_i` から一つずつ一次独立なベクトルを選べる（`rado_linear`）。
証明は論文どおり個数に関する帰納法：
* 空でない真部分集合 `I` で等号なら、`I` の中で選び、`U(I)` による商で残りを選んで持ち上げる。
* そうでなければ、一つの `U_m` の非零元 `u` の張る直線で割り、残りを選んで持ち上げる。
第8.44節「独立な列を補う手順」、第8.48節、第8.59節（補題8.9）で使う。
-/

namespace RectangularH3.DuetU2

open Module Submodule

variable {K : Type*} [Field K]

/- 商写像による像の次元。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_map_mkQ_add {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W S : Submodule K V) : finrank K (S.map W.mkQ) + finrank K W = finrank K ↥(S ⊔ W) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict S)
  rw [LinearMap.range_domRestrict] at h1
  have hker : LinearMap.ker (W.mkQ.domRestrict S) = W.comap S.subtype := by
    ext x; simp
  have h2 : finrank K ↥(W.comap S.subtype) = finrank K ↥(S ⊓ W) := by
    rw [← map_comap_subtype]
    exact ((Submodule.equivMapOfInjective S.subtype S.injective_subtype _).finrank_eq)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq S W
  rw [hker, h2] at h1
  omega

/- 商写像は有限上限と可換。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem map_finset_sup {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (f : V →ₗ[K] V') {ι : Type*} (s : Finset ι) (U : ι → Submodule K V) :
    (s.sup U).map f = s.sup (fun i => (U i).map f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [Finset.sup_insert, Submodule.map_sup, ih]

/- 商による組み合わせ：部分空間 `W` の中の独立な族と、商で独立な族を並べると独立。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem li_sum_of_quot {V : Type*} [AddCommGroup V] [Module K V] (W : Submodule K V)
    {ιA ιB : Type*} (vA : ιA → V) (hA : ∀ i, vA i ∈ W) (hAli : LinearIndependent K vA)
    (vB : ιB → V) (hB : LinearIndependent K (W.mkQ ∘ vB)) : LinearIndependent K (Sum.elim vA vB) := by
  let f : ιA → W := fun i => ⟨vA i, hA i⟩
  have hf : LinearIndependent K f := LinearIndependent.of_comp W.subtype hAli
  exact hf.sumElim_of_quotient vB hB

universe u v

/- 帰納法の本体。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rado_aux : ∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ι : Type v) [Fintype ι] [DecidableEq ι], Fintype.card ι = n → ∀ U : ι → Submodule K V,
    (∀ I : Finset ι, I.card ≤ finrank K ↥(I.sup U)) →
    ∃ w : ι → V, (∀ i, w i ∈ U i) ∧ LinearIndependent K w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ι _ _ hn U hU
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hn.trans h0)
    exact ⟨isEmptyElim, isEmptyElim, linearIndependent_empty_type⟩
  by_cases hex : ∃ I : Finset ι, I.Nonempty ∧ I ≠ Finset.univ ∧ finrank K ↥(I.sup U) = I.card
  · -- 等号の真部分集合がある場合
    obtain ⟨I, hIne, hIu, hIeq⟩ := hex
    let p : ι → Prop := fun i => i ∈ I
    have hcardI : Fintype.card {i // p i} = I.card := by simp [p]
    have hcardJ : Fintype.card {i // ¬ p i} = n - I.card := by
      rw [Fintype.card_subtype_compl, hcardI, hn]
    have hIlt : I.card < n := by
      rw [← hn, ← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hIu)
    have hIpos : 0 < I.card := hIne.card_pos
    -- `I` の中で選ぶ
    obtain ⟨wA, hwA, hwAli⟩ := ih I.card hIlt V {i // p i} hcardI (fun i => U i) (fun J => by
      have := hU (J.map (Function.Embedding.subtype _))
      rwa [Finset.card_map, Finset.sup_map] at this)
    -- 商で残りを選ぶ
    set W := I.sup U
    obtain ⟨wB, hwB, hwBli⟩ := ih (n - I.card) (by omega) (V ⧸ W) {i // ¬ p i} hcardJ
      (fun j => (U j).map W.mkQ) (fun J => by
        set J' := J.map (Function.Embedding.subtype _)
        have hdisj : Disjoint I J' := by
          rw [Finset.disjoint_left]; intro i hi hi'
          obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi'
          exact j.2 hi
        have h1 := hU (I ∪ J')
        rw [Finset.card_union_of_disjoint hdisj, Finset.sup_union, show I.sup U = W from rfl] at h1
        have h2 := finrank_map_mkQ_add W (J'.sup U)
        have h3 : J.sup (fun j => (U j).map W.mkQ) = (J'.sup U).map W.mkQ := by
          rw [map_finset_sup, Finset.sup_map]; rfl
        rw [h3]
        have hc : J'.card = J.card := Finset.card_map _
        rw [sup_comm] at h2
        omega)
    choose wL hwL hwLeq using fun j => (Submodule.mem_map.mp (hwB j))
    refine ⟨Sum.elim wA wL ∘ (Equiv.sumCompl p).symm, fun i => ?_, ?_⟩
    · by_cases hi : p i
      · simp only [Function.comp_apply, Equiv.sumCompl_symm_apply_of_pos hi, Sum.elim_inl]
        exact hwA ⟨i, hi⟩
      · simp only [Function.comp_apply, Equiv.sumCompl_symm_apply_of_neg hi, Sum.elim_inr]
        exact hwL ⟨i, hi⟩
    · rw [linearIndependent_equiv]
      refine li_sum_of_quot W wA (fun i => Finset.le_sup (f := U) i.2 (hwA i)) hwAli wL ?_
      have : W.mkQ ∘ wL = wB := funext hwLeq
      rw [this]; exact hwBli
  · -- 余裕がある場合：一点の直線で割る
    push Not at hex
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (hn ▸ hpos)
    obtain ⟨m⟩ := hne
    have hm1 : 1 ≤ finrank K ↥(U m) := by
      have := hU {m}; simpa using this
    have hUm : U m ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hm1; omega
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUm
    set W := K ∙ x
    let p : ι → Prop := fun i => i = m
    have hcardJ : Fintype.card {i // ¬ p i} = n - 1 := by
      rw [Fintype.card_subtype_compl, hn]; simp [p]
    obtain ⟨wB, hwB, hwBli⟩ := ih (n - 1) (by omega) (V ⧸ W) {i // ¬ p i} hcardJ
      (fun j => (U j).map W.mkQ) (fun J => by
        rcases J.eq_empty_or_nonempty with hJ | hJ
        · simp [hJ]
        set J' := J.map (Function.Embedding.subtype _)
        have hJ'ne : J'.Nonempty := hJ.map
        have hJ'u : J' ≠ Finset.univ := by
          intro h
          have : m ∈ J' := h ▸ Finset.mem_univ m
          obtain ⟨j, -, hj⟩ := Finset.mem_map.mp this
          exact j.2 hj
        have h1 := hU J'
        have h1' := hex J' hJ'ne hJ'u
        have h2 := finrank_map_mkQ_add W (J'.sup U)
        have hW : finrank K ↥W = 1 := finrank_span_singleton hx0
        have h4 : finrank K ↥(J'.sup U) ≤ finrank K ↥(J'.sup U ⊔ W) :=
          Submodule.finrank_mono le_sup_left
        have h3 : J.sup (fun j => (U j).map W.mkQ) = (J'.sup U).map W.mkQ := by
          rw [map_finset_sup, Finset.sup_map]; rfl
        rw [h3]
        have hc : J'.card = J.card := Finset.card_map _
        have h5 : J'.card < finrank K ↥(J'.sup U) := lt_of_le_of_ne h1 (Ne.symm h1')
        omega)
    choose wL hwL hwLeq using fun j => (Submodule.mem_map.mp (hwB j))
    let wA : {i // p i} → V := fun _ => x
    refine ⟨Sum.elim wA wL ∘ (Equiv.sumCompl p).symm, fun i => ?_, ?_⟩
    · by_cases hi : p i
      · simp only [Function.comp_apply, Equiv.sumCompl_symm_apply_of_pos hi, Sum.elim_inl, wA]
        rw [show i = m from hi]; exact hxU
      · simp only [Function.comp_apply, Equiv.sumCompl_symm_apply_of_neg hi, Sum.elim_inr]
        exact hwL ⟨i, hi⟩
    · rw [linearIndependent_equiv]
      have : Unique {i // p i} := ⟨⟨⟨m, rfl⟩⟩, fun i => Subtype.ext i.2⟩
      refine li_sum_of_quot W wA (fun _ => Submodule.mem_span_singleton_self x)
        (linearIndependent_unique_iff.mpr hx0) wL ?_
      have : W.mkQ ∘ wL = wB := funext hwLeq
      rw [this]; exact hwBli

/- **補題6.24（独立な代表元）。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rado_linear {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (U : ι → Submodule K V)
    (h : ∀ I : Finset ι, I.card ≤ finrank K ↥(I.sup U)) :
    ∃ w : ι → V, (∀ i, w i ∈ U i) ∧ LinearIndependent K w :=
  rado_aux _ V ι rfl U h

end RectangularH3.DuetU2
end

/- DuetU2.IntBasisVec -/
section
/-!
# 受け手の条件を第二ベクトルそのもので述べる

`intbasis_concrete` の具体的なデータ（交わりの基底 `X`、自由なベクトル `F`、係数行列 `C`）は、
第二ベクトル `y_t` そのものと交わりの基底 `X` から作れる。条件は各番号 `i` で

* 番号 `i` の点の第二ベクトル `y_t`（`M_i` 本）が一次独立、
* `X_i` と `X_{prv i}` を並べたものが一次独立で、どれも `U_i = span {y_t : t は番号 i}` に入る

ことだけである（`concrete_of_vectors`）。このとき `F_i` は `U_i` での基底の延長として取れ（`block_basis`）、
`C_i` は `y_t` の座標で、`y_t` が独立なので正則になる。

従って `S_r` は次から従う（`intbasis_vectors`）：
* 各点 `u` で、上の条件を満たす `y, X` で `U_{u.1} + U_{nxt u.1}` が全体となるものがある。
* 各受け手 `g` で、上の条件を満たす `y, z, X` で、受け手の集合（`J` の係数は結合が `span X_{u.1}` に入る係数全体）が全体を張る。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule


variable {a b c : ℕ} {prv : Fin a → Fin a} {d f : Fin a → ℕ}

/- 部分空間の中で、小さい部分空間を法として独立なベクトルを `n` 本取る。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem extend_li {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T S : Submodule ℂ V) (hTS : T ≤ S) (n : ℕ) (hn : finrank ℂ S = finrank ℂ T + n) :
    ∃ F : Fin n → V, (∀ r, F r ∈ S) ∧ LinearIndependent ℂ (T.mkQ ∘ F) := by
  classical
  have h1 := finrank_map_mkQ_add T S
  rw [sup_eq_left.mpr hTS] at h1
  set Wq := S.map T.mkQ
  have hWq : finrank ℂ Wq = n := by omega
  let B : Basis (Fin n) ℂ Wq := (Module.finBasis ℂ Wq).reindex (finCongr hWq)
  have hmem : ∀ r, ∃ s ∈ S, T.mkQ s = (B r : V ⧸ T) := fun r => (Submodule.mem_map).mp (B r).2
  choose F hFS hFq using hmem
  refine ⟨F, hFS, ?_⟩
  have : T.mkQ ∘ F = Wq.subtype ∘ B := funext fun r => hFq r
  rw [this]
  exact B.linearIndependent.map' Wq.subtype (Submodule.ker_subtype _)

/- 番号 `i` の基底：`X_i, X_{prv i}` を `U_i` の基底に延長する。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem block_basis {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (i : Fin a) (yb : Lab prv d f i → V) (hy : LinearIndependent ℂ yb)
    (X : Fin (d i) → V) (X' : Fin (d (prv i)) → V) (hXX : LinearIndependent ℂ (Sum.elim X X'))
    (hX : ∀ r, X r ∈ span ℂ (Set.range yb)) (hX' : ∀ r, X' r ∈ span ℂ (Set.range yb)) :
    ∃ F : Fin (f i) → V, (∀ s, F s ∈ span ℂ (Set.range yb)) ∧
      LinearIndependent ℂ (Sum.elim X (Sum.elim X' F)) := by
  classical
  set S := span ℂ (Set.range yb)
  set T := span ℂ (Set.range (Sum.elim X X'))
  have hTS : T ≤ S := by
    rw [span_le]; rintro _ ⟨k, rfl⟩
    rcases k with r | r
    · exact hX r
    · exact hX' r
  have hS : finrank ℂ S = d i + (d (prv i) + f i) := by
    rw [finrank_span_eq_card hy]; simp [Fintype.card_sum]
  have hT : finrank ℂ T = d i + d (prv i) := by
    rw [finrank_span_eq_card hXX]; simp [Fintype.card_sum]
  obtain ⟨F, hFS, hFq⟩ := extend_li T S hTS (f i) (by omega)
  refine ⟨F, hFS, ?_⟩
  have hli := li_sum_of_quot T (Sum.elim X X') (fun k => subset_span ⟨k, rfl⟩) hXX F hFq
  have : Sum.elim X (Sum.elim X' F) = Sum.elim (Sum.elim X X') F ∘ (Equiv.sumAssoc _ _ _).symm := by
    funext k; rcases k with r | r | s <;> rfl
  rw [this]
  exact hli.comp _ (Equiv.injective _)

/- 番号 `i` の点の第二ベクトルの張る空間。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Ublk (y : IBPt prv d f → Fin b → ℂ) (i : Fin a) : Submodule ℂ (Fin b → ℂ) :=
  span ℂ (Set.range fun k : Lab prv d f i => y ⟨i, k⟩)

/- 番号ごとの条件。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def BlockOK (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ) : Prop :=
  ∀ i : Fin a, LinearIndependent ℂ (fun k : Lab prv d f i => y ⟨i, k⟩) ∧
    LinearIndependent ℂ (Sum.elim (X i) (X (prv i))) ∧
    (∀ r, X i r ∈ Ublk y i) ∧ (∀ r, X (prv i) r ∈ Ublk y i)

/- **第二ベクトルから具体的なデータを作る。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem concrete_of_vectors (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ)
    (hB : BlockOK y X) :
    ∃ (Fc : (i : Fin a) → Fin (f i) → Fin b → ℂ) (Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ),
      (∀ i, (Cc i).det ≠ 0) ∧ (∀ i, LinearIndependent ℂ (bC (prv := prv) X Fc i)) ∧
      (∀ i, span ℂ (Set.range (bC (prv := prv) X Fc i)) = Ublk y i) ∧ yC X Fc Cc = y := by
  classical
  have hF : ∀ i, ∃ F : Fin (f i) → Fin b → ℂ, (∀ s, F s ∈ Ublk y i) ∧
      LinearIndependent ℂ (Sum.elim (X i) (Sum.elim (X (prv i)) F)) := fun i =>
    block_basis (d := d) (f := f) i (fun k : Lab prv d f i => y ⟨i, k⟩) (hB i).1 (X i) (X (prv i)) (hB i).2.1
      (hB i).2.2.1 (hB i).2.2.2
  choose Fc hFU hFli using hF
  have hli : ∀ i, LinearIndependent ℂ (bC (prv := prv) X Fc i) := hFli
  have hspan : ∀ i, span ℂ (Set.range (bC (prv := prv) X Fc i)) = Ublk y i := by
    intro i
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [span_le]; rintro _ ⟨k, rfl⟩
      rcases k with r | r | s
      · exact (hB i).2.2.1 r
      · exact (hB i).2.2.2 r
      · exact hFU i s
    · rw [finrank_span_eq_card (hli i), Ublk, finrank_span_eq_card (hB i).1]
  have hC : ∀ i (k : Lab prv d f i), ∃ cf : Lab prv d f i → ℂ, ∑ k', cf k' • bC (prv := prv) X Fc i k' = y ⟨i, k⟩ := by
    intro i k
    have : y ⟨i, k⟩ ∈ span ℂ (Set.range (bC (prv := prv) X Fc i)) := by
      rw [hspan i]; exact subset_span ⟨k, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
  choose Cf hCf using hC
  let Cc : (i : Fin a) → Matrix (Lab prv d f i) (Lab prv d f i) ℂ := fun i => Matrix.of fun k k' => Cf i k k'
  have hyC : yC X Fc Cc = y := by
    funext t; obtain ⟨i, k⟩ := t; exact hCf i k
  refine ⟨Fc, Cc, fun i => ?_, hli, hspan, hyC⟩
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hv0
  have hsum : ∑ k, v k • y ⟨i, k⟩ = 0 := by
    calc ∑ k, v k • y ⟨i, k⟩ = ∑ k, v k • ∑ k', Cc i k k' • bC (prv := prv) X Fc i k' := by
          refine sum_congr rfl (fun k _ => ?_); rw [← hCf i k]; rfl
      _ = ∑ k', (∑ k, v k * Cc i k k') • bC (prv := prv) X Fc i k' := by
          simp_rw [smul_sum, smul_smul, sum_smul]; rw [sum_comm]
      _ = 0 := by
          refine sum_eq_zero (fun k' _ => ?_)
          have := congrFun hv k'
          simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
          rw [this, zero_smul]
  funext k
  exact Fintype.linearIndependent_iff.mp (hB i).1 v hsum k

/- **第二ベクトルによる受け手の条件から `S_r`。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem intbasis_vectors {N : ℕ} (hN : 2 ≤ N) (hc : 0 < c) {nxt : Fin a → Fin a}
    (hpn : ∀ i, prv (nxt i) = i)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type*} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hFv : ∀ u : IBPt prv d f, ∃ (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ),
      BlockOK y X ∧ Ublk y u.1 ⊔ Ublk y (nxt u.1) = ⊤)
    (hcv : ∀ g, ∃ (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ)
      (z : IBPt prv d f → Fin c → ℂ), BlockOK y X ∧
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst y z (fun u => WspC y (X u.1) u.1) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)) := by
  refine intbasis_concrete hN hc hpn lc uo vsc dst hdist hdst t3i g3 (fun u => ?_) (fun g => ?_)
  · obtain ⟨y, X, hB, hU⟩ := hFv u
    obtain ⟨Fc, Cc, hdet, -, hsp, -⟩ := concrete_of_vectors y X hB
    exact ⟨X, Fc, Cc, hdet _, hdet _, by rw [hsp, hsp]; exact hU⟩
  · obtain ⟨y, X, z, hB, hsp⟩ := hcv g
    obtain ⟨Fc, Cc, hdet, hli, -, hy⟩ := concrete_of_vectors y X hB
    refine ⟨X, Fc, Cc, z, fun u _ => ⟨hdet _, hdet _, hli _⟩, ?_⟩
    rw [hy]; exact hsp

end RectangularH3.DuetU2
end

/- U2Central58 -/
section
open RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

/- A single family of vectors works for all adjacent blocks at once.
    Symbols for the intersection of blocks i and nxt i are counted once. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem source58 (ne:∀i,prv i≠i) (ji:∀i,nxt i≠i) (jp:∀i,nxt i≠prv i)
    (sz:∀i,d i+d (prv i)+f i+d (nxt i)+f (nxt i)=b):
    ∃ (y:IBPt prv d f→Fin b→ℂ) (X:(i:Fin a)→Fin (d i)→Fin b→ℂ),
      BlockOK y X ∧ ∀i,Ublk y i ⊔ Ublk y (nxt i)=⊤:=by
  let y:IBPt prv d f→Fin b→ℂ:=fun t=>rows57 (d:=d) (f:=f) (prv:=prv) b t.1 t.2
  let X:∀i,Fin (d i)→Fin b→ℂ:=fun i r=>curve57 (A:=ID57 d f) b (.inl ⟨i,r⟩)
  refine ⟨y,X,?_,fun i=>adjacent57 i (nxt i) (ne i) (ji i) (jp i) (sz i)⟩
  intro i
  have hli:LinearIndependent ℂ (fun k:Lab prv d f i=>y ⟨i,k⟩):=by
    apply system57 (tag57 (prv:=prv) (d:=d) (f:=f) i) (tagInj57 i (ne i))
    simp only [Lab57,Fintype.card_sum,Fintype.card_fin]
    have :=sz i
    omega
  let sub:Fin (d i) ⊕ Fin (d (prv i))→Lab prv d f i:=
    Sum.elim Sum.inl (fun x=>.inr (.inl x))
  have inj:Function.Injective sub:=by
    rintro (x|x) (z|z) h <;> simp [sub] at h ⊢ <;> exact h
  have eq:Sum.elim (X i) (X (prv i))=(fun k:Lab prv d f i=>y ⟨i,k⟩) ∘ sub:=by
    funext k;cases k <;> rfl
  refine ⟨hli,by rw [eq]; exact hli.comp _ inj,?_,?_⟩
  · intro r
    exact Submodule.subset_span ⟨.inl r,rfl⟩
  intro r
  exact Submodule.subset_span ⟨.inr (.inl r),rfl⟩

/- Only the receiver spans are needed once the dimensions are fixed. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem send58 (hc:0<c) (hpn:∀ i,prv (nxt i)=i)
    (ne:∀i,prv i≠i) (ji:∀i,nxt i≠i) (jp:∀i,nxt i≠prv i)
    (sz:∀i,d i+d (prv i)+f i+d (nxt i)+f (nxt i)=b)
    (lc uo vsc : IBPt prv d f → ℂ) (dst : IBPt prv d f → Fin a)
    (hdist : ∀ j u : IBPt prv d f, j ≠ u → j.1 = u.1 → (lc j ≠ lc u ∨ uo j ≠ uo u))
    (hdst : ∀ j u : IBPt prv d f, j.1 = u.1 → lc j = lc u → dst j = dst u)
    {κ3 : Type} [Fintype κ3] (t3i : κ3 → IBPt prv d f) (g3 : κ3 → Fin a)
    (hcv : ∀ g, ∃ (y : IBPt prv d f → Fin b → ℂ) (X : (i : Fin a) → Fin (d i) → Fin b → ℂ)
      (z : IBPt prv d f → Fin c → ℂ), BlockOK y X ∧
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst y z (fun u => WspC y (X u.1) u.1) t3i g3 g) = ⊤) :
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)):=by
  obtain ⟨y,X,hB,all⟩:=source58 ne ji jp sz
  exact intbasis_vectors (le_refl 2) hc hpn lc uo vsc dst hdist hdst t3i g3
    (fun u=>⟨y,X,hB,all u.1⟩) hcv
end
end RectangularH3.U2Jan
end

/- DuetU2.Annihilator -/
section
/-!
# 張る空間と消滅空間の次元

`S ⊆ F^ι` に対し、内積で `S` を消すベクトル全体 `ann S` について
`dim span S + dim ann S = |ι|`（`finrank_span_add_finrank_ann`）。
第8.43節の「消滅空間の次元」から階数を読む操作と、連立系の解空間の次元を
係数行の張る空間の次元で書く操作に使う。
-/

namespace RectangularH3.DuetU2

open Module Submodule Matrix

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

/- `S` を内積で消すベクトルの空間。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ann (S : Set (ι → F)) : Submodule F (ι → F) where
  carrier := {x | ∀ s ∈ S, x ⬝ᵥ s = 0}
  add_mem' := by intro a b ha hb s hs; rw [add_dotProduct, ha s hs, hb s hs, add_zero]
  zero_mem' := by intro s _; rw [zero_dotProduct]
  smul_mem' := by intro c a ha s hs; rw [smul_dotProduct, ha s hs, smul_zero]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mem_ann {S : Set (ι → F)} {x : ι → F} : x ∈ ann S ↔ ∀ s ∈ S, x ⬝ᵥ s = 0 := Iff.rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_span_add_finrank_ann (S : Set (ι → F)) :
    finrank F (span F S) + finrank F (ann S) = Fintype.card ι := by
  classical
  let B : (ι → F) →ₗ[F] Module.Dual F (ι → F) :=
    LinearMap.mk₂ F (fun x y => x ⬝ᵥ y) add_dotProduct smul_dotProduct dotProduct_add
      dotProduct_smul
  let φ := (span F S).subtype.dualMap ∘ₗ B
  have hker : LinearMap.ker φ = ann S := by
    ext x
    simp only [LinearMap.mem_ker, mem_ann]
    constructor
    · intro h s hs
      have := LinearMap.congr_fun h ⟨s, subset_span hs⟩
      simpa [φ, B] using this
    · intro h
      ext ⟨s, hs⟩
      simp only [φ, B, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply,
        LinearMap.mk₂_apply, LinearMap.zero_apply]
      induction hs using Submodule.span_induction with
      | mem y hy => exact h y hy
      | zero => exact dotProduct_zero x
      | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
      | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (K := F) (p := span F S) f
    refine ⟨fun i => g (Pi.single i 1), ?_⟩
    ext ⟨s, hs⟩
    have : f ⟨s, hs⟩ = g s := by
      rw [← hg]; rfl
    rw [this]
    simp only [φ, B, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply,
      LinearMap.mk₂_apply]
    conv_rhs => rw [show s = ∑ i, s i • Pi.single i (1 : F) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_fintype_fun_eq_card] at this
  exact this

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_ann_le (S : Set (ι → F)) (r : ℕ) (h : r ≤ finrank F (span F S)) :
    finrank F (ann S) ≤ Fintype.card ι - r := by
  have := finrank_span_add_finrank_ann S; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem le_finrank_span (S : Set (ι → F)) (δ : ℕ) (h : finrank F (ann S) ≤ δ) :
    Fintype.card ι - δ ≤ finrank F (span F S) := by
  have := finrank_span_add_finrank_ann S; omega

end RectangularH3.DuetU2
end

/- DuetU2.Local72 -/
section
/-!
# 一座標ごとの Vandermonde 系（第8.42節）

第8.42節の区間の入出力は、`V` の座標ごとに独立な Vandermonde 系に分かれる。座標 `c` の上の
未知数は節点 `μ_x`（相異なる非零数）ごとの値 `ξ_x` で、条件は連続する指数 `i ∈ [i₀, i₀ + r)` について
`Σ_x μ_x^i ξ_x = 0`、および出力が零なら `ξ_γ = 0`。

* `vrow_zero`：`r` が節点数以上なら `ξ = 0`。
* `vrow_zero_unit`：`r + 1` が節点数以上で `ξ_γ = 0` なら `ξ = 0`。
* `vrow_unit_li`：`r < 節点数` なら `r` 本の行と単位行は一次独立。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Module Submodule Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- 指数 `i` の Vandermonde 行。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def vrow (μ : ι → ℂ) (i : ℕ) : ι → ℂ := fun x => μ x ^ i

omit [DecidableEq ι] in
/- 多項式 `f` に対応する行の結合：`Σ_x μ_x^{i₀} f(μ_x) ξ_x = Σ_j f_j (vrow (i₀ + j) ⬝ ξ)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_poly_vrow (μ : ι → ℂ) (ξ : ι → ℂ) (i0 : ℕ) (f : ℂ[X]) :
    ∑ x, μ x ^ i0 * f.eval (μ x) * ξ x =
      ∑ j ∈ range (f.natDegree + 1), f.coeff j * (vrow μ (i0 + j) ⬝ᵥ ξ) := by
  simp only [vrow, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  rw [eval_eq_sum_range, mul_sum, sum_mul]
  exact sum_congr rfl (fun j _ => by rw [pow_add]; ring)

/- `r` が節点数以上なら零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem vrow_zero (μ : ι → ℂ) (hμ : Function.Injective μ) (hμ0 : ∀ x, μ x ≠ 0) (i0 r : ℕ)
    (hr : Fintype.card ι ≤ r) (ξ : ι → ℂ) (h : ∀ i, i0 ≤ i → i < i0 + r → vrow μ i ⬝ᵥ ξ = 0) :
    ξ = 0 := by
  classical
  funext y
  -- y 以外で消えるラグランジュ基底
  let f : ℂ[X] := ∏ x ∈ univ.erase y, (X - C (μ x))
  have hfdeg : f.natDegree = Fintype.card ι - 1 := by
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp [card_erase_of_mem (mem_univ y)]
  have hfy : f.eval (μ y) ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro x hx
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun e => (mem_erase.mp hx).1 (hμ e).symm
  have hfx : ∀ x, x ≠ y → f.eval (μ x) = 0 := by
    intro x hx
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hx, mem_univ x⟩) (by simp)
  have key := sum_poly_vrow μ ξ i0 f
  have hR : ∑ j ∈ range (f.natDegree + 1), f.coeff j * (vrow μ (i0 + j) ⬝ᵥ ξ) = 0 := by
    refine sum_eq_zero (fun j hj => ?_)
    have := mem_range.mp hj
    have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨y⟩
    rw [h (i0 + j) (by omega) (by omega), mul_zero]
  rw [hR] at key
  rw [sum_eq_single y (fun x _ hx => by rw [hfx x hx]; ring) (by simp)] at key
  rcases mul_eq_zero.mp key with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases Nat.eq_zero_or_pos i0 with hi | hi
      · subst hi; simp at h2
      · exact absurd (pow_eq_zero_iff (by omega) |>.mp h2) (hμ0 y)
    · exact absurd h2 hfy
  · exact h1

/- `r + 1` が節点数以上で `ξ_γ = 0` なら零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem vrow_zero_unit (μ : ι → ℂ) (hμ : Function.Injective μ) (hμ0 : ∀ x, μ x ≠ 0)
    (i0 r : ℕ) (γ : ι) (hr : Fintype.card ι ≤ r + 1) (ξ : ι → ℂ) (hγ : ξ γ = 0)
    (h : ∀ i, i0 ≤ i → i < i0 + r → vrow μ i ⬝ᵥ ξ = 0) : ξ = 0 := by
  classical
  funext y
  by_cases hyγ : y = γ
  · rw [hyγ, hγ]; rfl
  let f : ℂ[X] := ∏ x ∈ (univ.erase y).erase γ, (X - C (μ x))
  have hcard : ((univ.erase y).erase γ).card = Fintype.card ι - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hyγ, mem_univ γ⟩),
      card_erase_of_mem (mem_univ y), card_univ]; omega
  have hfdeg : f.natDegree = Fintype.card ι - 2 := by
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp [hcard]
  have hfy : f.eval (μ y) ≠ 0 := by
    rw [eval_prod, prod_ne_zero_iff]
    intro x hx
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun e => (mem_erase.mp (mem_erase.mp hx).2).1 (hμ e).symm
  have hfx : ∀ x, x ≠ y → x ≠ γ → f.eval (μ x) = 0 := by
    intro x hx hxγ
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hxγ, mem_erase.mpr ⟨hx, mem_univ x⟩⟩) (by simp)
  have hcard2 : 2 ≤ Fintype.card ι := by
    have := Finset.card_le_univ ({y, γ} : Finset ι)
    rw [card_pair hyγ] at this; exact this
  have key := sum_poly_vrow μ ξ i0 f
  have hR : ∑ j ∈ range (f.natDegree + 1), f.coeff j * (vrow μ (i0 + j) ⬝ᵥ ξ) = 0 := by
    refine sum_eq_zero (fun j hj => ?_)
    have := mem_range.mp hj
    rw [h (i0 + j) (by omega) (by omega), mul_zero]
  rw [hR] at key
  rw [sum_eq_single y (fun x _ hx => by
    by_cases hxγ : x = γ
    · rw [hxγ, hγ, mul_zero]
    · rw [hfx x hx hxγ]; ring) (by simp)] at key
  rcases mul_eq_zero.mp key with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases Nat.eq_zero_or_pos i0 with hi | hi
      · subst hi; simp at h2
      · exact absurd (pow_eq_zero_iff (by omega) |>.mp h2) (hμ0 y)
    · exact absurd h2 hfy
  · exact h1

/- `r` 本の Vandermonde 行と単位行の一次独立性（`r < 節点数`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem vrow_unit_li (μ : ι → ℂ) (hμ : Function.Injective μ) (hμ0 : ∀ x, μ x ≠ 0)
    (i0 r : ℕ) (γ : ι) (hr : r < Fintype.card ι) :
    LinearIndependent ℂ (Option.elim' (Pi.single γ (1 : ℂ))
      (fun j : Fin r => vrow μ (i0 + j))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- 多項式 f = Σ g_j X^j
  let f : ℂ[X] := ∑ j : Fin r, C (g (some j)) * X ^ (j : ℕ)
  have hfdeg : f.natDegree < r ∨ f = 0 := by
    by_cases hf : f = 0
    · exact Or.inr hf
    · left
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simp [f] at hf
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)) (Nat.sub_lt h0 one_pos)
        exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hval : ∀ x, μ x ^ i0 * f.eval (μ x) + g none * (if x = γ then 1 else 0) = 0 := by
    intro x
    have := congrFun hg x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Fintype.sum_option] at this
    simp only [Option.elim', vrow, Pi.single_apply] at this
    simp only [f, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum]
    rw [add_comm]
    convert this using 2
    exact sum_congr rfl (fun j _ => by rw [pow_add]; ring)
  -- f は γ 以外の全節点で零
  have hroots : ∀ x, x ≠ γ → f.eval (μ x) = 0 := by
    intro x hx
    have := hval x
    rw [if_neg hx, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (hμ0 x))
  have hf0 : f = 0 := by
    rcases hfdeg with hd | hd
    · by_contra hne
      have hsub : ((univ.erase γ).image μ) ⊆ f.roots.toFinset := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        rw [Multiset.mem_toFinset, mem_roots hne]
        exact hroots x (mem_erase.mp hx).1
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ hμ, card_erase_of_mem (mem_univ γ), card_univ] at h1
      have h2 := (Multiset.toFinset_card_le f.roots).trans (card_roots' f)
      omega
    · exact hd
  have hgs : ∀ j : Fin r, g (some j) = 0 := by
    intro j
    have := congrArg (fun p => p.coeff (j : ℕ)) hf0
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [sum_eq_single j (fun i _ hi => if_neg (fun e => hi (Fin.ext e.symm)))
      (by simp)] at this
    simpa using this
  intro o
  rcases o with _ | j
  · have := hval γ
    rw [hf0, eval_zero, mul_zero, zero_add, if_pos rfl, mul_one] at this
    exact this
  · exact hgs j

end RectangularH3.DuetU2
end

/- DuetU2.Sys72 -/
section
/-!
# 連立系 (72) の一般形

区間を `j = 0, …, S` とし、各区間の未知ベクトル `Z_j ∈ ℂ^ι` に対して
* `A_0 Z_0 = 0`（初期の入力は零）
* `A_i Z_j = 0`（`1 ≤ i ≤ b_j`）
* `A_0 Z_{j+1} = Out_j Z_j`（つなぎ）
* `Out_S Z_S = 0`（末端）
を課す。論文の (72) は `A_i = N D₀^i`、`Out_j = N T D₀^{b_j}`。係数行の集合 `rows72` を内積で
消す空間として解空間 `Sol72` を定める（`Annihilator`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable {ι : Type*} [Fintype ι] {S : ℕ}

/- 区間 `j` に置いた行。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def blk (j : Fin (S + 1)) (r : ι → ℂ) : Fin (S + 1) × ι → ℂ :=
  fun x => if x.1 = j then r x.2 else 0


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dot_blk (Z : Fin (S + 1) × ι → ℂ) (j : Fin (S + 1)) (r : ι → ℂ) :
    Z ⬝ᵥ blk j r = ∑ a, Z (j, a) * r a := by
  rw [dotProduct, Fintype.sum_prod_type, sum_eq_single j]
  · simp [blk]
  · intro j' _ hj; simp [blk, hj]
  · simp

variable (S)

/- 連立系 (72) の係数行。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def rows72 {v : ℕ} (A : ℕ → Fin v → ι → ℂ) (Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    Set (Fin (S + 1) × ι → ℂ) :=
  {r | ∃ c, r = blk 0 (A 0 c)} ∪
  {r | ∃ (j : Fin (S + 1)) (i : ℕ) (c : Fin v), 1 ≤ i ∧ i ≤ b j ∧ r = blk j (A i c)} ∪
  {r | ∃ (j : Fin S) (c : Fin v),
    r = blk j.succ (A 0 c) - blk (Fin.castSucc j) (Out j c)} ∪
  {r | ∃ c, r = blk (Fin.last S) (Out S c)}

/- 解空間。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Sol72 {v : ℕ} (A : ℕ → Fin v → ι → ℂ) (Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    Submodule ℂ (Fin (S + 1) × ι → ℂ) := ann (rows72 S A Out b)

variable {S}

section Mem

variable {v : ℕ} {A : ℕ → Fin v → ι → ℂ} {Out : ℕ → Fin v → ι → ℂ} {b : ℕ → ℕ}
  {Z : Fin (S + 1) × ι → ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sol72_init (hZ : Z ∈ Sol72 S A Out b) (c : Fin v) : ∑ a, Z (0, a) * A 0 c a = 0 := by
  rw [← dot_blk]; exact hZ _ (Or.inl (Or.inl (Or.inl ⟨c, rfl⟩)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sol72_mid (hZ : Z ∈ Sol72 S A Out b) (j : Fin (S + 1)) (i : ℕ) (hi1 : 1 ≤ i)
    (hib : i ≤ b j) (c : Fin v) : ∑ a, Z (j, a) * A i c a = 0 := by
  rw [← dot_blk]; exact hZ _ (Or.inl (Or.inl (Or.inr ⟨j, i, c, hi1, hib, rfl⟩)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sol72_link (hZ : Z ∈ Sol72 S A Out b) (j : Fin S) (c : Fin v) :
    ∑ a, Z (j.succ, a) * A 0 c a = ∑ a, Z (Fin.castSucc j, a) * Out j c a := by
  have := hZ _ (Or.inl (Or.inr ⟨j, c, rfl⟩))
  rw [dotProduct_sub, dot_blk, dot_blk, sub_eq_zero] at this
  exact this

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sol72_last (hZ : Z ∈ Sol72 S A Out b) (c : Fin v) :
    ∑ a, Z (Fin.last S, a) * Out S c a = 0 := by
  rw [← dot_blk]; exact hZ _ (Or.inr ⟨c, rfl⟩)

end Mem

end RectangularH3.DuetU2
end

/- DuetU2.Eta72 -/
section
/-!
# 連立系 (72)：倍率の変換と η の半連続性（第8.41節）

* `mem_sol72_iff`：解の条件の書き下し。
* `finrank_sol72_smul`：出力を `ε ≠ 0` 倍しても解空間の次元は同じ（`Z_j ↦ ε^j Z_j`、論文の `Z_j = η^{1-j} Z̃_j`）。
* `finrank_sol72_semicont`：出力の行が `η` の多項式なら、有限個を除く `η` で解空間の次元は `η = 0` 以下。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix Polynomial

variable {ι : Type*} [Fintype ι] {S v : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mem_sol72_iff (A : ℕ → Fin v → ι → ℂ) (Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ)
    (Z : Fin (S + 1) × ι → ℂ) :
    Z ∈ Sol72 S A Out b ↔
      (∀ c, ∑ a, Z (0, a) * A 0 c a = 0) ∧
      (∀ (j : Fin (S + 1)) (i : ℕ) c, 1 ≤ i → i ≤ b j → ∑ a, Z (j, a) * A i c a = 0) ∧
      (∀ (j : Fin S) c, ∑ a, Z (j.succ, a) * A 0 c a = ∑ a, Z (Fin.castSucc j, a) * Out j c a) ∧
      (∀ c, ∑ a, Z (Fin.last S, a) * Out S c a = 0) := by
  constructor
  · intro hZ
    exact ⟨sol72_init hZ, fun j i c h1 h2 => sol72_mid hZ j i h1 h2 c, sol72_link hZ, sol72_last hZ⟩
  · rintro ⟨h0, h1, h2, h3⟩ r hr
    rcases hr with ((⟨c, rfl⟩ | ⟨j, i, c, hi1, hi2, rfl⟩) | ⟨j, c, rfl⟩) | ⟨c, rfl⟩
    · rw [dot_blk]; exact h0 c
    · rw [dot_blk]; exact h1 j i c hi1 hi2
    · rw [dotProduct_sub, dot_blk, dot_blk, sub_eq_zero]; exact h2 j c
    · rw [dot_blk]; exact h3 c

/- 出力を `ε` 倍した系との同型。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_sol72_smul (A : ℕ → Fin v → ι → ℂ) (Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ)
    (ε : ℂ) (hε : ε ≠ 0) :
    finrank ℂ (Sol72 S A (fun j t a => ε * Out j t a) b) = finrank ℂ (Sol72 S A Out b) := by
  let Φ : (Fin (S + 1) × ι → ℂ) ≃ₗ[ℂ] (Fin (S + 1) × ι → ℂ) :=
    { toFun := fun Z x => ε ^ (x.1 : ℕ) * Z x
      invFun := fun Z x => (ε ^ (x.1 : ℕ))⁻¹ * Z x
      map_add' := fun _ _ => by funext x; simp [mul_add]
      map_smul' := fun _ _ => by funext x; simp; ring
      left_inv := fun Z => by funext x; simp [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hε)]
      right_inv := fun Z => by funext x; simp [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε)] }
  have hmap : (Sol72 S A Out b).map Φ.toLinearMap = Sol72 S A (fun j t a => ε * Out j t a) b := by
    ext W
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      rw [mem_sol72_iff]
      obtain ⟨h0, h1, h2, h3⟩ := (mem_sol72_iff A Out b Z).mp hZ
      refine ⟨fun c => ?_, fun j i c hi1 hi2 => ?_, fun j c => ?_, fun c => ?_⟩
      · simp only [LinearEquiv.coe_coe]
        show ∑ a, ε ^ ((0 : Fin (S + 1)) : ℕ) * Z (0, a) * A 0 c a = 0
        simp [h0 c]
      · show ∑ a, ε ^ (j : ℕ) * Z (j, a) * A i c a = 0
        simp only [mul_assoc]; rw [← mul_sum, h1 j i c hi1 hi2, mul_zero]
      · show ∑ a, ε ^ ((j.succ : Fin (S + 1)) : ℕ) * Z (j.succ, a) * A 0 c a =
          ∑ a, ε ^ ((Fin.castSucc j : Fin (S + 1)) : ℕ) * Z (Fin.castSucc j, a) * (ε * Out j c a)
        simp only [Fin.val_succ, Fin.val_castSucc, mul_assoc]
        rw [← mul_sum, h2 j c, mul_sum]
        refine sum_congr rfl (fun a _ => by ring)
      · show ∑ a, ε ^ ((Fin.last S : Fin (S + 1)) : ℕ) * Z (Fin.last S, a) * (ε * Out S c a) = 0
        have : ∀ a, ε ^ ((Fin.last S : Fin (S + 1)) : ℕ) * Z (Fin.last S, a) * (ε * Out S c a) =
            (ε ^ (S : ℕ) * ε) * (Z (Fin.last S, a) * Out S c a) := fun a => by simp; ring
        simp only [this]; rw [← mul_sum, h3 c, mul_zero]
    · intro hW
      refine ⟨Φ.symm W, ?_, by simp⟩
      show Φ.symm W ∈ Sol72 S A Out b
      rw [mem_sol72_iff] at hW ⊢
      obtain ⟨h0, h1, h2, h3⟩ := hW
      refine ⟨fun c => ?_, fun j i c hi1 hi2 => ?_, fun j c => ?_, fun c => ?_⟩
      · show ∑ a, (ε ^ ((0 : Fin (S + 1)) : ℕ))⁻¹ * W (0, a) * A 0 c a = 0
        simp [h0 c]
      · show ∑ a, (ε ^ (j : ℕ))⁻¹ * W (j, a) * A i c a = 0
        simp only [mul_assoc]; rw [← mul_sum, h1 j i c hi1 hi2, mul_zero]
      · show ∑ a, (ε ^ ((j.succ : Fin (S + 1)) : ℕ))⁻¹ * W (j.succ, a) * A 0 c a =
          ∑ a, (ε ^ ((Fin.castSucc j : Fin (S + 1)) : ℕ))⁻¹ * W (Fin.castSucc j, a) * Out j c a
        simp only [Fin.val_succ, Fin.val_castSucc, mul_assoc]
        rw [← mul_sum, h2 j c, mul_sum]
        refine sum_congr rfl (fun a _ => ?_)
        rw [pow_succ]; field_simp
      · show ∑ a, (ε ^ ((Fin.last S : Fin (S + 1)) : ℕ))⁻¹ * W (Fin.last S, a) * Out S c a = 0
        have h3' : ∑ a, W (Fin.last S, a) * Out S c a = 0 := by
          have := h3 c
          rw [show (∑ a, W (Fin.last S, a) * (ε * Out S c a)) =
            ε * ∑ a, W (Fin.last S, a) * Out S c a by
              rw [mul_sum]; exact sum_congr rfl (fun a _ => by ring)] at this
          exact (mul_eq_zero.mp this).resolve_left hε
        simp only [mul_assoc]; rw [← mul_sum, h3', mul_zero]
  rw [← hmap, LinearEquiv.finrank_map_eq]

/-! ### 番号付きの行と半連続性 -/

/- 区間 `j` に置いた多項式の行。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def blkP (j : Fin (S + 1)) (r : ι → ℂ[X]) : Fin (S + 1) × ι → ℂ[X] :=
  fun x => if x.1 = j then r x.2 else 0

/- 番号付きの係数行（範囲外の中間の行は零）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def rowsP (B : ℕ) (A : ℕ → Fin v → ι → ℂ) (OutP : ℕ → Fin v → ι → ℂ[X])
    (b : ℕ → ℕ) :
    (Fin v ⊕ (Fin (S + 1) × Fin B × Fin v) ⊕ (Fin S × Fin v) ⊕ Fin v) → Fin (S + 1) × ι → ℂ[X]
  | Sum.inl c => blkP 0 (fun a => C (A 0 c a))
  | Sum.inr (Sum.inl (j, i, c)) =>
      if (i : ℕ) + 1 ≤ b j then blkP j (fun a => C (A ((i : ℕ) + 1) c a)) else 0
  | Sum.inr (Sum.inr (Sum.inl (j, c))) =>
      blkP j.succ (fun a => C (A 0 c a)) - blkP (Fin.castSucc j) (OutP j c)
  | Sum.inr (Sum.inr (Sum.inr c)) => blkP (Fin.last S) (OutP S c)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ann_rowsP (B : ℕ) (A : ℕ → Fin v → ι → ℂ) (OutP : ℕ → Fin v → ι → ℂ[X]) (b : ℕ → ℕ)
    (hB : ∀ j : Fin (S + 1), b j ≤ B) (ε : ℂ) :
    ann (Set.range fun k x => (rowsP B A OutP b k x).eval ε) =
      Sol72 S A (fun j t a => (OutP j t a).eval ε) b := by
  ext Z
  rw [mem_ann, mem_sol72_iff]
  have hblk : ∀ (j : Fin (S + 1)) (r : ι → ℂ[X]),
      (fun x => (blkP j r x).eval ε) = blk j (fun a => (r a).eval ε) := by
    intro j r; funext x; simp only [blkP, blk]; split_ifs <;> simp
  constructor
  · intro h
    refine ⟨fun c => ?_, fun j i c hi1 hi2 => ?_, fun j c => ?_, fun c => ?_⟩
    · have := h _ ⟨Sum.inl c, rfl⟩
      simp only [rowsP, hblk, eval_C] at this
      rwa [dot_blk] at this
    · have := h _ ⟨Sum.inr (Sum.inl (j, ⟨i - 1, by have := hB j; omega⟩, c)), rfl⟩
      simp only [rowsP, show i - 1 + 1 = i by omega, if_pos hi2, hblk, eval_C] at this
      rwa [dot_blk] at this
    · have := h _ ⟨Sum.inr (Sum.inr (Sum.inl (j, c))), rfl⟩
      dsimp only at this
      have e : (fun x => (rowsP B A OutP b (Sum.inr (Sum.inr (Sum.inl (j, c)))) x).eval ε) =
          blk j.succ (fun a => A 0 c a) - blk (Fin.castSucc j) (fun a => (OutP j c a).eval ε) := by
        funext x; simp only [rowsP, Pi.sub_apply, eval_sub, blkP, blk]; split_ifs <;> simp
      rw [e, dotProduct_sub, dot_blk, dot_blk, sub_eq_zero] at this
      exact this
    · have := h _ ⟨Sum.inr (Sum.inr (Sum.inr c)), rfl⟩
      simp only [rowsP, hblk] at this
      rwa [dot_blk] at this
  · rintro ⟨h0, h1, h2, h3⟩ r ⟨k, rfl⟩
    rcases k with c | (⟨j, i, c⟩ | (⟨j, c⟩ | c))
    · simp only [rowsP, hblk, eval_C]; rw [dot_blk]; exact h0 c
    · simp only [rowsP]
      split_ifs with hi
      · simp only [hblk, eval_C]; rw [dot_blk]; exact h1 j _ c (by omega) hi
      · simp
    · have e : (fun x => (rowsP B A OutP b (Sum.inr (Sum.inr (Sum.inl (j, c)))) x).eval ε) =
          blk j.succ (fun a => A 0 c a) - blk (Fin.castSucc j) (fun a => (OutP j c a).eval ε) := by
        funext x; simp only [rowsP, Pi.sub_apply, eval_sub, blkP, blk]; split_ifs <;> simp
      dsimp only
      rw [e, dotProduct_sub, dot_blk, dot_blk, sub_eq_zero]; exact h2 j c
    · simp only [rowsP, hblk]; rw [dot_blk]; exact h3 c

/- **η の半連続性。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_sol72_semicont (B : ℕ) (A : ℕ → Fin v → ι → ℂ) (OutP : ℕ → Fin v → ι → ℂ[X])
    (b : ℕ → ℕ) (hB : ∀ j : Fin (S + 1), b j ≤ B) (T : Finset ℂ) :
    ∃ ε, ε ∉ T ∧ ε ≠ 0 ∧
      finrank ℂ (Sol72 S A (fun j t a => (OutP j t a).eval ε) b) ≤
        finrank ℂ (Sol72 S A (fun j t a => (OutP j t a).eval 0) b) := by
  obtain ⟨ε, h1, h2, h3⟩ := exists_finrank_span_ge_of_limit (rowsP B A OutP b) (rowsP B A OutP b)
    (fun _ => 0) (fun k i => by simp) T
  refine ⟨ε, h1, h2, ?_⟩
  have h3' : finrank ℂ (span ℂ (Set.range fun k x => (rowsP (S := S) B A OutP b k x).eval 0)) ≤
      finrank ℂ (span ℂ (Set.range fun k x => (rowsP (S := S) B A OutP b k x).eval ε)) := h3
  rw [← ann_rowsP B A OutP b hB ε, ← ann_rowsP B A OutP b hB 0]
  have e1 := finrank_span_add_finrank_ann (ι := Fin (S + 1) × ι)
    (Set.range fun k x => (rowsP (S := S) B A OutP b k x).eval ε)
  have e2 := finrank_span_add_finrank_ann (ι := Fin (S + 1) × ι)
    (Set.range fun k x => (rowsP (S := S) B A OutP b k x).eval 0)
  omega

end RectangularH3.DuetU2
end

/- DuetU2.SmallB -/
section
/-!
# 第8.40節：極限の消滅形式から (72) の解へ（P < 2l）

第二座標の位置 `q` ごとの評価ベクトル `x_q ∈ U = ker N_e`（固有基底での座標）が、
極限の関係
* 番号付きの位置：`x_{start i + m} = λ (x_{start i + m - 1} + [m = 1, i ≥ 1] θ x_{start i - 1})`、
* 通常列：`Σ_{ρ < o} τ^ρ x_{K - o + ρ} = 0`（`τ = θ²`）
を満たすとき、区間の初期ベクトル `Z_i = x_{start i} + [i ≥ 1] θ x_{start i - 1}` は固有基底の (72) の解で
（`zof_mem`）、`Z = 0` なら全ての `x_q` が零（`zof_inj`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule

variable {P v : ℕ}

/- 区間 `i` の先頭位置 `Σ_{i' < i} (b_{i'} + 1)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def startP (b : ℕ → ℕ) (i : ℕ) : ℕ := ∑ i' ∈ range i, (b i' + 1)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startP_succ (b : ℕ → ℕ) (i : ℕ) : startP b (i + 1) = startP b i + b i + 1 := by
  simp [startP, sum_range_succ]; ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startP_ge (b : ℕ → ℕ) (i : ℕ) : i ≤ startP b i := by
  induction i with
  | zero => simp [startP]
  | succ i ih => rw [startP_succ]; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startP_mono (b : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : startP b i ≤ startP b j := by
  induction j with
  | zero => simp at h; subst h; rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [startP_succ]; omega
    · rw [show i = j + 1 by omega]

/- 区間の初期ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Zof (b : ℕ → ℕ) (S : ℕ) (θ : Fin P → ℂ) (x : ℕ → Fin P → ℂ) : Fin (S + 1) × Fin P → ℂ :=
  fun ih => x (startP b ih.1) ih.2 + if 1 ≤ (ih.1 : ℕ) then θ ih.2 * x (startP b ih.1 - 1) ih.2 else 0

/- 極限の関係。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure LimRel (b : ℕ → ℕ) (S o : ℕ) (lam θ : Fin P → ℂ) (Ne : Fin v → Fin P → ℂ)
    (x : ℕ → Fin P → ℂ) : Prop where
  hU : ∀ q, q < startP b S + b S + 2 → ∀ c, ∑ h, Ne c h * x q h = 0
  hord : ∀ h, ∑ ρ ∈ range o, (θ h ^ 2) ^ ρ * x (startP b S + b S + 2 - o + ρ) h = 0
  hnum : ∀ i, i ≤ S → ∀ m, 1 ≤ m → m ≤ b i → ∀ h,
    x (startP b i + m) h = lam h * (x (startP b i + m - 1) h +
      if m = 1 ∧ 1 ≤ i then θ h * x (startP b i - 1) h else 0)

variable {b : ℕ → ℕ} {S o : ℕ} {lam θ : Fin P → ℂ} {Ne : Fin v → Fin P → ℂ} {x : ℕ → Fin P → ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem limrel_pow (hL : LimRel b S o lam θ Ne x) (i : ℕ) (hi : i ≤ S) :
    ∀ m, m ≤ b i → ∀ h, x (startP b i + m) h =
      lam h ^ m * (x (startP b i) h + if 1 ≤ i ∧ 1 ≤ m then θ h * x (startP b i - 1) h else 0) := by
  intro m
  induction m with
  | zero => intro _ h; simp
  | succ m ih =>
    intro hm h
    rw [hL.hnum i hi (m + 1) (by omega) hm h, show startP b i + (m + 1) - 1 = startP b i + m by omega]
    rcases m with _ | m
    · simp only [zero_add, pow_one, add_zero, true_and]
      by_cases hi1 : 1 ≤ i <;> simp [hi1]
    · rw [ih (by omega) h]
      simp only [show ¬ (m + 1 + 1 = 1) by omega, false_and, if_false, add_zero,
        show (1 ≤ m + 1) by omega, and_true, show (1 ≤ m + 1 + 1) by omega]
      ring

/- **極限の消滅形式は (72) の解を与える。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem zof_mem (hθ : ∀ h, θ h ^ 3 = 1) (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hL : LimRel b S o lam θ Ne x) :
    Zof b S θ x ∈ Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b := by
  have hK : ∀ i, i ≤ S → startP b i + b i ≤ startP b S + b S := fun i hi => by
    rcases Nat.lt_or_ge i S with h | h
    · have := startP_mono b (show i + 1 ≤ S by omega); rw [startP_succ] at this; omega
    · rw [show i = S by omega]
  -- 区間 `i` の値 `x_{start i + m} = λ^m Z_i`（`1 ≤ m`）
  have hval : ∀ (i : Fin (S + 1)) m, 1 ≤ m → m ≤ b i → ∀ h,
      x (startP b i + m) h = lam h ^ m * Zof b S θ x (i, h) := by
    intro i m hm1 hm h
    rw [limrel_pow hL i (by omega) m hm h, Zof]
    by_cases hi : 1 ≤ (i : ℕ) <;> simp [hi, hm1]
  rw [mem_sol72_iff]
  refine ⟨fun c => ?_, fun j i c hi1 hi2 => ?_, fun j c => ?_, fun c => ?_⟩
  · have := hL.hU (startP b 0) (by simp [startP]) c
    simpa [Zof, mul_comm] using this
  · have := hL.hU (startP b j + i) (by have := hK j (by omega); omega) c
    rw [← this]
    refine sum_congr rfl (fun h _ => ?_)
    rw [hval j i hi1 hi2 h]; ring
  · -- つなぎ：`Z_{j+1} = x_{L} + θ x_{start (j+1) - 1}`、`x_{start(j+1)-1} = λ^{b_j} Z_j`
    have hlast : ∀ h, x (startP b (j.succ : ℕ) - 1) h = lam h ^ b j * Zof b S θ x (Fin.castSucc j, h) := by
      intro h
      have e : startP b (j.succ : ℕ) - 1 = startP b (Fin.castSucc j : ℕ) + b j := by
        simp only [Fin.val_succ, Fin.val_castSucc]; rw [startP_succ]; omega
      rw [e]
      exact hval (Fin.castSucc j) (b j) (hbpos j j.2) le_rfl h
    have hU := hL.hU (startP b (j.succ : ℕ))
      (by have := hK (j + 1) (by omega); simp only [Fin.val_succ]; have := hbpos j j.2; omega) c
    have : ∀ h, Zof b S θ x (j.succ, h) * (Ne c h * lam h ^ 0) =
        Ne c h * x (startP b (j.succ : ℕ)) h +
          Zof b S θ x (Fin.castSucc j, h) * (Ne c h * θ h * lam h ^ b j) := by
      intro h
      simp only [Zof, Fin.val_succ, show 1 ≤ (j : ℕ) + 1 by omega, if_true]
      rw [show startP b ((j : ℕ) + 1) - 1 = startP b (j.succ : ℕ) - 1 by simp, hlast h]
      simp only [Zof, Fin.val_castSucc]; ring
    simp only [this, sum_add_distrib, hU, zero_add]
  · -- 末端
    have hU' := hL.hU (startP b S + b S + 1) (by omega) c
    rcases ho with ⟨rfl, hS⟩ | ⟨rfl, hb0, hS1⟩
    · -- `x_last + τ x_end = 0`
      have hlast : ∀ h, x (startP b S + b S) h = lam h ^ b S * Zof b S θ x (Fin.last S, h) := by
        intro h
        rcases hS with hS0 | hbS
        · by_cases hb : 1 ≤ b S
          · exact hval (Fin.last S) (b S) hb le_rfl h
          · simp only [show b S = 0 by omega, add_zero, pow_zero, one_mul, Zof, Fin.val_last]
            simp [hS0]
        · exact hval (Fin.last S) (b S) hbS le_rfl h
      have hrel : ∀ h, θ h * x (startP b S + b S) h = - x (startP b S + b S + 1) h := by
        intro h
        have := hL.hord h
        simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
          show startP b S + b S + 2 - 2 = startP b S + b S by omega] at this
        have e : θ h * (θ h ^ 2 * x (startP b S + b S + 1) h) = x (startP b S + b S + 1) h := by
          rw [← mul_assoc, ← pow_succ', hθ h, one_mul]
        rw [show startP b S + b S + 0 = startP b S + b S by omega] at this
        linear_combination θ h * this - e
      have : ∀ h, Zof b S θ x (Fin.last S, h) * (Ne c h * θ h * lam h ^ b S) =
          - (Ne c h * x (startP b S + b S + 1) h) := by
        intro h; rw [← mul_neg, ← hrel h, hlast h]; ring
      simp only [this, sum_neg_distrib, hU', neg_zero]
    · -- `x_{K-3} + τ x_{K-2} + τ² x_{K-1} = 0`
      have hS' : startP b S - 1 + 1 = startP b S := by have := startP_ge b S; omega
      have hrel : ∀ h, θ h * Zof b S θ x (Fin.last S, h) = - x (startP b S + b S + 1) h := by
        intro h
        have := hL.hord h
        simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one, hb0,
          add_zero, show startP b S + 2 - 3 = startP b S - 1 by omega] at this
        rw [show startP b S - 1 + 1 = startP b S by omega,
          show startP b S - 1 + 2 = startP b S + 1 by omega] at this
        simp only [Zof, Fin.val_last, show 1 ≤ S by omega, if_true, hb0, add_zero]
        have e3 := hθ h
        linear_combination θ h ^ 2 * this -
          (θ h * x (startP b S) h + (θ h ^ 3 + 1) * x (startP b S + 1) h) * e3
      have : ∀ h, Zof b S θ x (Fin.last S, h) * (Ne c h * θ h * lam h ^ b S) =
          - (Ne c h * x (startP b S + b S + 1) h) := by
        intro h
        have hr := hrel h
        rw [hb0] at hr ⊢
        simp only [add_zero, pow_zero, mul_one] at hr ⊢
        linear_combination Ne c h * hr
      simp only [this, sum_neg_distrib, hU', neg_zero]

/- **単射性：`Z = 0` なら全ての `x_q = 0`。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem zof_inj (hθ : ∀ h, θ h ^ 3 = 1) (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hL : LimRel b S o lam θ Ne x) (hZ : Zof b S θ x = 0) :
    ∀ q, q < startP b S + b S + 2 → x q = 0 := by
  have hZ' : ∀ (i : Fin (S + 1)) h, Zof b S θ x (i, h) = 0 := fun i h => congrFun hZ (i, h)
  -- 区間の中は零、区間の先頭も零（帰納法）
  have hin : ∀ i, i ≤ S → ∀ m, m ≤ b i → x (startP b i + m) = 0 := by
    intro i
    induction i with
    | zero =>
      intro _ m hm; funext h
      rw [limrel_pow hL 0 (by omega) m hm h]
      have := hZ' 0 h
      simp only [Zof, Fin.val_zero, show ¬ (1 ≤ 0) by omega, if_false, add_zero] at this
      simp [this]
    | succ i ih =>
      intro hi m hm; funext h
      have hprev : x (startP b (i + 1) - 1) h = 0 := by
        have e : startP b (i + 1) - 1 = startP b i + b i := by rw [startP_succ]; omega
        rw [e, ih (by omega) (b i) le_rfl]; rfl
      have h0 : x (startP b (i + 1)) h = 0 := by
        have := hZ' ⟨i + 1, by omega⟩ h
        simp only [Zof, show 1 ≤ i + 1 by omega, if_true, hprev, mul_zero, add_zero] at this
        exact this
      rw [limrel_pow hL (i + 1) hi m hm h, h0, hprev]; simp
  intro q hq
  -- `q` は区間の中か末尾
  by_cases hqe : q = startP b S + b S + 1
  · funext h
    have hlast : x (startP b S + b S) h = 0 := by rw [hin S le_rfl (b S) le_rfl]; rfl
    have := hL.hord h
    rcases ho with ⟨rfl, -⟩ | ⟨rfl, hb0, hS1⟩
    · simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
        show startP b S + b S + 2 - 2 = startP b S + b S by omega, add_zero, hlast] at this
      rw [hqe]
      have hθ0 : θ h ≠ 0 := fun h0 => by have := hθ h; rw [h0] at this; norm_num at this
      simpa [hθ0] using this
    · have hS' : 1 ≤ startP b S := (startP_ge b S).trans' hS1
      have hm1 : x (startP b S - 1) h = 0 := by
        obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
        have e : startP b (S' + 1) - 1 = startP b S' + b S' := by rw [startP_succ]; omega
        rw [e, hin S' (by omega) (b S') le_rfl]; rfl
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul, pow_one, hb0,
        add_zero, show startP b S + 2 - 3 = startP b S - 1 by omega,
        show startP b S - 1 + 1 = startP b S by omega,
        show startP b S - 1 + 2 = startP b S + 1 by omega, hm1] at this
      have h0 : x (startP b S) h = 0 := by
        have := hin S le_rfl 0 (by omega); simp only [add_zero] at this; rw [this]; rfl
      rw [h0, mul_zero, zero_add] at this
      rw [hqe, hb0, add_zero]
      have hθ0 : θ h ≠ 0 := fun h0 => by have := hθ h; rw [h0] at this; norm_num at this
      simpa [hθ0] using this
  · -- `q ≤ start S + b S`：ある区間 `i` で `start i ≤ q ≤ start i + b i`
    have hq' : q ≤ startP b S + b S := by omega
    have : ∃ i, i ≤ S ∧ startP b i ≤ q ∧ q ≤ startP b i + b i := by
      by_contra hne
      push Not at hne
      -- `start i ≤ q` は全ての `i ≤ S` で成り立つ（帰納法）
      have : ∀ i, i ≤ S → startP b i ≤ q := by
        intro i
        induction i with
        | zero => intro _; simp [startP]
        | succ i ih =>
          intro hi
          have h1 := ih (by omega)
          have h2 := hne i (by omega) h1
          rw [startP_succ]; omega
      have := hne S le_rfl (this S le_rfl); omega
    obtain ⟨i, hi, h1, h2⟩ := this
    have := hin i hi (q - startP b i) (by omega)
    rwa [show startP b i + (q - startP b i) = q by omega] at this

end RectangularH3.DuetU2
end

/- DuetU2.SmallPos -/
section
/-!
# 第8.40節：第二座標の位置と ε の冪（P < 2l）

位置 `startP i + m`（`1 ≤ m ≤ b_i`）を「番号付き」と呼ぶ（`isNum`）。区間の先頭 `startP i` は番号付きでない。
`cntP q` は `q` 以下の番号付きの位置の数で、`startP i + m` では `Σ_{i' < i} b_{i'} + m`（`cntP_start`）。
-/

namespace RectangularH3.DuetU2

open Finset

variable (b : ℕ → ℕ) (S : ℕ)

/- 番号付きの位置。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def isNum (q : ℕ) : Prop := ∃ i, i ≤ S ∧ startP b i < q ∧ q ≤ startP b i + b i

/- `q` 以下の番号付きの位置の数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def cntP (q : ℕ) : ℕ :=
  open Classical in ((range (q + 1)).filter (isNum b S)).card

variable {b S}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem not_isNum_start (i : ℕ) : ¬ isNum b S (startP b i) := by
  rintro ⟨i', -, h1, h2⟩
  rcases Nat.lt_or_ge i' i with h | h
  · have := startP_mono b (show i' + 1 ≤ i by omega); rw [startP_succ] at this; omega
  · have := startP_mono b h; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem isNum_mid {i m : ℕ} (hi : i ≤ S) (hm1 : 1 ≤ m) (hm : m ≤ b i) :
    isNum b S (startP b i + m) := ⟨i, hi, by omega, by omega⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cntP_zero : cntP b S 0 = 0 := by
  classical
  unfold cntP
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx
  have : x = 0 := by simpa using hx
  subst this
  exact not_isNum_start (S := S) 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cntP_succ (q : ℕ) :
    cntP b S (q + 1) = cntP b S q + (open Classical in if isNum b S (q + 1) then 1 else 0) := by
  classical
  unfold cntP
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cntP_mono {q q' : ℕ} (h : q ≤ q') : cntP b S q ≤ cntP b S q' := by
  classical
  unfold cntP
  exact card_le_card (filter_subset_filter _ (range_subset_range.mpr (by omega)))

/- `cntP (startP i + m) = Σ_{i' < i} b_{i'} + m`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cntP_start : ∀ i, i ≤ S → ∀ m, m ≤ b i →
    cntP b S (startP b i + m) = (∑ i' ∈ range i, b i') + m := by
  intro i
  induction i with
  | zero =>
    intro _ m hm
    induction m with
    | zero => simp [startP, cntP_zero]
    | succ m ih =>
      have hn : isNum b S (startP b 0 + m + 1) := by
        rw [show startP b 0 + m + 1 = startP b 0 + (m + 1) by omega]
        exact isNum_mid (by omega) (by omega) hm
      rw [show startP b 0 + (m + 1) = startP b 0 + m + 1 by omega, cntP_succ, ih (by omega),
        if_pos hn]
      ring
  | succ i ih =>
    intro hi m hm
    induction m with
    | zero =>
      have hn : ¬ isNum b S (startP b i + b i + 1) := by
        rw [← startP_succ]; exact not_isNum_start _
      rw [add_zero, startP_succ, cntP_succ, ih (by omega) (b i) le_rfl, if_neg hn]
      simp [sum_range_succ]
    | succ m ihm =>
      have hn : isNum b S (startP b (i + 1) + m + 1) := by
        rw [show startP b (i + 1) + m + 1 = startP b (i + 1) + (m + 1) by omega]
        exact isNum_mid hi (by omega) hm
      rw [show startP b (i + 1) + (m + 1) = startP b (i + 1) + m + 1 by omega, cntP_succ,
        ihm (by omega), if_pos hn]
      ring

/- 位置の分解：`q ≤ startP S + b S` はある区間 `i ≤ S` で `startP i ≤ q ≤ startP i + b i`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_interval {q : ℕ} (hq : q ≤ startP b S + b S) :
    ∃ i, i ≤ S ∧ startP b i ≤ q ∧ q ≤ startP b i + b i := by
  by_contra hne
  push Not at hne
  have : ∀ i, i ≤ S → startP b i ≤ q := by
    intro i
    induction i with
    | zero => intro _; simp [startP]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hne i (by omega) h1
      rw [startP_succ]; omega
  have := hne S le_rfl (this S le_rfl); omega

/- 番号付きの位置の直前：`q = startP i + m` が番号付きなら、`q - 1` が番号付きなのは `m ≥ 2` のとき。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem isNum_pred_iff {i m : ℕ} (hi : i ≤ S) (hm1 : 1 ≤ m) (hm : m ≤ b i) :
    isNum b S (startP b i + m - 1) ↔ 2 ≤ m := by
  constructor
  · intro h
    by_contra hm2
    rw [show startP b i + m - 1 = startP b i by omega] at h
    exact not_isNum_start i h
  · intro hm2
    rw [show startP b i + m - 1 = startP b i + (m - 1) by omega]
    exact isNum_mid hi (by omega) (by omega)

/- 番号付きの位置は区間の中。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem isNum_decomp {q : ℕ} (h : isNum b S q) :
    ∃ i m, i ≤ S ∧ 1 ≤ m ∧ m ≤ b i ∧ q = startP b i + m := by
  obtain ⟨i, hi, h1, h2⟩ := h
  exact ⟨i, q - startP b i, hi, by omega, by omega, by omega⟩

/- 連続する二つの位置がともに番号付きでないことはない（`b_j ≥ 1`、`j < S`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem not_two_nonnum (hbpos : ∀ j, j < S → 1 ≤ b j) {q : ℕ} (hq : isNum b S q) (hq3 : 3 ≤ q) :
    isNum b S (q - 1) ∨ isNum b S (q - 2) := by
  obtain ⟨i, m, hi, hm1, hm, rfl⟩ := isNum_decomp hq
  by_cases hm2 : 2 ≤ m
  · left; exact (isNum_pred_iff hi hm1 hm).mpr hm2
  · right
    have hm1' : m = 1 := by omega
    subst hm1'
    -- `q - 2 = startP i - 1` は前の区間の末尾
    have hi1 : 1 ≤ i := by
      by_contra h0
      have : i = 0 := by omega
      subst this; simp [startP] at hq3
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [show startP b (i' + 1) + 1 - 2 = startP b i' + b i' by rw [startP_succ]; omega]
    exact isNum_mid (by omega) (hbpos i' (by omega)) le_rfl

end RectangularH3.DuetU2
end

/- DuetU2.ShiftBasis -/
section
/-!
# 補間の基底 `P_s` と係数抽出の恒等式（第6.15節、第8.28節、第8.40節）

`H` を次数 `p` のモニック多項式とし、`P_s` を `H / T^{p-s}` の多項式部分とする
（`P_s = Σ_{i ≤ s} h_{p-s+i} T^i`、モニックで次数 `s`、`P_p = H`）。論文の三つの事実：
* `T P_s` は `P_{s+1}` と定数だけ違う（`X_mul_Pb`）。
* `T^l P_s = P_{s+l} + (次数 l 未満)`（`s + l ≤ p`、`X_pow_mul_Pb`）。
* `H` を法とすると、`s + l ≥ p` では次数 `l` 未満（`X_pow_mul_Pb_modByMonic_high`）。
論文の恒等式 `Σ_h w_{a,h} t_h^l P_s(t_h) = 1_{s+l=a}`（`0 ≤ l ≤ a`）は、`T^l P_s mod H` の
`P_a` 成分が `1_{s+l=a}` であることで、これらから従う（`P_b` は三角な基底で、次数 `l` 未満の多項式は
`P_0, …, P_{l-1}` だけで書ける）。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset

variable {K : Type*} [Field K]

/- `P_s = Σ_{i ≤ s} h_{p-s+i} T^i`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Pb (H : K[X]) (p s : ℕ) : K[X] :=
  ∑ i ∈ range (s + 1), C (H.coeff (p - s + i)) * X ^ i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Pb_coeff (H : K[X]) (p s k : ℕ) :
    (Pb H p s).coeff k = if k ≤ s then H.coeff (p - s + k) else 0 := by
  classical
  simp only [Pb, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Pb_natDegree_le (H : K[X]) (p s : ℕ) : (Pb H p s).natDegree ≤ s := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [Pb_coeff, if_neg (by exact_mod_cast (not_le.mpr hk))]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Pb_coeff_top (H : K[X]) (p s : ℕ) (hH : H.Monic) (hdeg : H.natDegree = p)
    (hs : s ≤ p) : (Pb H p s).coeff s = 1 := by
  rw [Pb_coeff, if_pos le_rfl, Nat.sub_add_cancel hs, ← hdeg]
  exact hH

/- `P_p = H`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Pb_top (H : K[X]) (p : ℕ) (hdeg : H.natDegree = p) : Pb H p p = H := by
  ext k
  rw [Pb_coeff, Nat.sub_self, zero_add]
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/- `T P_s = P_{s+1} - h_{p-s-1}`（`s < p`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem X_mul_Pb (H : K[X]) (p s : ℕ) (hs : s < p) :
    X * Pb H p s = Pb H p (s + 1) - C (H.coeff (p - s - 1)) := by
  ext k
  rw [coeff_sub, coeff_C, Pb_coeff]
  rcases k with _ | k
  · simp only [mul_comm X, coeff_mul_X_zero, Nat.zero_le, add_zero, if_pos]
    rw [show p - (s + 1) = p - s - 1 by omega, sub_self]
  · rw [coeff_X_mul, Pb_coeff, if_neg (Nat.succ_ne_zero k), sub_zero]
    by_cases hk : k ≤ s
    · rw [if_pos hk, if_pos (by omega)]; congr 1; omega
    · rw [if_neg hk, if_neg (by omega)]

/- `T^l P_s = P_{s+l} + R`、`deg R < l`（`s + l ≤ p`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem X_pow_mul_Pb (H : K[X]) (p s : ℕ) :
    ∀ l, s + l ≤ p → ∃ R : K[X], X ^ l * Pb H p s = Pb H p (s + l) + R ∧
      (R = 0 ∨ R.natDegree < l) := by
  intro l
  induction l with
  | zero => intro _; exact ⟨0, by simp, Or.inl rfl⟩
  | succ l ih =>
    intro hl
    obtain ⟨R, hR, hRdeg⟩ := ih (by omega)
    refine ⟨X * R - C (H.coeff (p - (s + l) - 1)), ?_, ?_⟩
    · rw [pow_succ, mul_comm (X ^ l) X, mul_assoc, hR, mul_add, X_mul_Pb H p (s + l) (by omega)]
      rw [show s + (l + 1) = s + l + 1 by omega]
      ring
    · by_cases h0 : X * R - C (H.coeff (p - (s + l) - 1)) = 0
      · exact Or.inl h0
      · right
        refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
        rw [natDegree_C, Nat.max_zero]
        rcases hRdeg with hR0 | hRd
        · rw [hR0, mul_zero, natDegree_zero]; omega
        · refine lt_of_le_of_lt natDegree_mul_le ?_
          rw [natDegree_X]; omega

/- `H` を法として、`s + l ≥ p`（`s ≤ p`、`l < p`）なら `T^l P_s` の余りは次数 `l` 未満。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem X_pow_mul_Pb_modByMonic_high (H : K[X]) (p s l : ℕ) (hH : H.Monic)
    (hdeg : H.natDegree = p) (hs : s ≤ p) (hsl : p ≤ s + l) (hl : l < p) :
    ((X ^ l * Pb H p s) %ₘ H = 0) ∨ ((X ^ l * Pb H p s) %ₘ H).natDegree < l := by
  obtain ⟨R, hR, hRdeg⟩ := X_pow_mul_Pb H p s (p - s) (by omega)
  rw [show s + (p - s) = p by omega, Pb_top H p hdeg] at hR
  have hsplit : X ^ l * Pb H p s = X ^ (s + l - p) * H + X ^ (s + l - p) * R := by
    rw [← mul_add, ← hR, ← mul_assoc, ← pow_add]
    congr 2; omega
  have hlow : (X ^ (s + l - p) * R = 0) ∨ (X ^ (s + l - p) * R).natDegree < l := by
    rcases hRdeg with h0 | hd
    · left; rw [h0, mul_zero]
    · by_cases hz : X ^ (s + l - p) * R = 0
      · exact Or.inl hz
      · right
        refine lt_of_le_of_lt natDegree_mul_le ?_
        rw [natDegree_X_pow]; omega
  have hdeg' : (X ^ (s + l - p) * R).degree < H.degree := by
    rw [degree_eq_natDegree hH.ne_zero, hdeg]
    rcases hlow with h0 | hd
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (lt_trans hd hl))
  have hmod : (X ^ l * Pb H p s) %ₘ H = X ^ (s + l - p) * R :=
    (div_modByMonic_unique (X ^ (s + l - p)) _ hH ⟨by rw [hsplit]; ring, hdeg'⟩).2
  rw [hmod]; exact hlow

/-! ## 三角な基底としての `P_b` と係数抽出 -/

section Basis

variable (H : K[X]) (p : ℕ) (hH : H.Monic) (hdeg : H.natDegree = p)

include hH hdeg in
/- 次数 `m` 未満（`m ≤ p`）の多項式は `P_0, …, P_{m-1}` の一次結合。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem expand_Pb : ∀ m, m ≤ p → ∀ f : K[X], (f = 0 ∨ f.natDegree < m) →
    ∃ c : ℕ → K, f = ∑ b ∈ range m, c b • Pb H p b ∧ ∀ b, m ≤ b → c b = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ f hf
    rcases hf with h0 | h
    · exact ⟨0, by simp [h0], fun _ _ => rfl⟩
    · omega
  | succ m ih =>
    intro hm f hf
    set g := f - f.coeff m • Pb H p m with hg
    have hgdeg : g = 0 ∨ g.natDegree < m := by
      by_cases hg0 : g = 0
      · exact Or.inl hg0
      · right
        have hle : g.natDegree ≤ m := by
          refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · rcases hf with h0 | h
            · rw [h0, natDegree_zero]; exact Nat.zero_le _
            · omega
          · exact (natDegree_smul_le _ _).trans (Pb_natDegree_le H p m)
        have hcm : g.coeff m = 0 := by
          rw [hg, coeff_sub, coeff_smul, Pb_coeff_top H p m hH hdeg (by omega), smul_eq_mul,
            mul_one, sub_self]
        rcases Nat.lt_or_ge g.natDegree m with h | h
        · exact h
        · exfalso
          have : g.natDegree = m := le_antisymm hle h
          rw [← this] at hcm
          exact hg0 (leadingCoeff_eq_zero.mp hcm)
    obtain ⟨c, hc, hc0⟩ := ih (by omega) g hgdeg
    refine ⟨Function.update c m (f.coeff m), ?_, fun b hb => ?_⟩
    · rw [Finset.sum_range_succ, Function.update_self]
      have : ∑ b ∈ range m, Function.update c m (f.coeff m) b • Pb H p b =
          ∑ b ∈ range m, c b • Pb H p b := by
        refine Finset.sum_congr rfl (fun b hb => ?_)
        rw [Function.update_of_ne (by simp at hb; omega)]
      rw [this, ← hc, hg, sub_add_cancel]
    · rw [Function.update_of_ne (by omega)]; exact hc0 b (by omega)

include hH hdeg in
/- 係数は一意（`P_b` は三角でモニック）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Pb_coord_unique : ∀ m, m ≤ p → ∀ d : ℕ → K,
    ∑ b ∈ range m, d b • Pb H p b = 0 → ∀ b, b < m → d b = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ b hb; omega
  | succ m ih =>
    intro hm d hsum b hb
    rw [Finset.sum_range_succ] at hsum
    have hlow : (∑ b ∈ range m, d b • Pb H p b).coeff m = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero (fun b' hb' => ?_)
      rw [coeff_smul, coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Pb_natDegree_le H p b') (by simpa using hb')), smul_zero]
    have hdm : d m = 0 := by
      have := congrArg (fun f => f.coeff m) hsum
      simp only [coeff_add, hlow, zero_add, coeff_smul, smul_eq_mul, coeff_zero] at this
      rwa [Pb_coeff_top H p m hH hdeg (by omega), mul_one] at this
    rcases Nat.lt_or_ge b m with h | h
    · rw [hdm, zero_smul, add_zero] at hsum
      exact ih (by omega) d hsum b h
    · have : b = m := by omega
      rw [this]; exact hdm

include hH hdeg in
/- **係数抽出の恒等式（第6.15節・第8.28節）。** `l ≤ a < p`、`s < p` なら、`T^l P_s mod H` を
`P_b` で展開したときの `P_a` の係数は `1_{s+l=a}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem coeff_extraction (s l a : ℕ) (hs : s < p) (hla : l ≤ a) (ha : a < p) :
    ∃ c : ℕ → K, (X ^ l * Pb H p s) %ₘ H = ∑ b ∈ range p, c b • Pb H p b ∧
      c a = if s + l = a then 1 else 0 := by
  classical
  by_cases hsl : s + l < p
  · obtain ⟨R, hR, hRdeg⟩ := X_pow_mul_Pb H p s l hsl.le
    obtain ⟨c, hc, hc0⟩ := expand_Pb H p hH hdeg l (by omega) R hRdeg
    have hdegf : (X ^ l * Pb H p s).degree < H.degree := by
      rw [degree_eq_natDegree hH.ne_zero, hdeg]
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      rw [degree_X_pow]
      refine lt_of_le_of_lt (add_le_add le_rfl (degree_le_of_natDegree_le (Pb_natDegree_le H p s))) ?_
      exact_mod_cast (show l + s < p by omega)
    refine ⟨Function.update c (s + l) (c (s + l) + 1), ?_, ?_⟩
    · rw [(modByMonic_eq_self_iff hH).mpr hdegf, hR, hc]
      have hext : ∀ b ∈ range p, Function.update c (s + l) (c (s + l) + 1) b • Pb H p b =
          c b • Pb H p b + (if b = s + l then Pb H p b else 0) := by
        intro b _
        by_cases hb : b = s + l
        · subst hb; rw [Function.update_self, add_smul, one_smul, if_pos rfl]
        · rw [Function.update_of_ne hb, if_neg hb, add_zero]
      rw [Finset.sum_congr rfl hext, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr hsl)]
      have hsplit : ∑ b ∈ range p, c b • Pb H p b = ∑ b ∈ range l, c b • Pb H p b := by
        rw [← Finset.sum_range_add_sum_Ico _ (show l ≤ p by omega)]
        rw [Finset.sum_eq_zero (s := Finset.Ico l p) (fun b hb => by
          rw [hc0 b (Finset.mem_Ico.mp hb).1, zero_smul]), add_zero]
      rw [hsplit, add_comm]
    · by_cases h : s + l = a
      · rw [if_pos h, ← h, Function.update_self, hc0 (s + l) (by omega), zero_add]
      · rw [if_neg h, Function.update_of_ne (Ne.symm h), hc0 a hla]
  · push Not at hsl
    have hr := X_pow_mul_Pb_modByMonic_high H p s l hH hdeg hs.le hsl (by omega)
    obtain ⟨c, hc, hc0⟩ := expand_Pb H p hH hdeg l (by omega) _ hr
    refine ⟨c, ?_, ?_⟩
    · rw [hc, ← Finset.sum_range_add_sum_Ico _ (show l ≤ p by omega)]
      rw [Finset.sum_eq_zero (s := Finset.Ico l p) (fun b hb => by
        rw [hc0 b (Finset.mem_Ico.mp hb).1, zero_smul]), add_zero]
    · rw [if_neg (by omega), hc0 a hla]

end Basis

end RectangularH3.DuetU2
end

/- DuetU2.Interp828 -/
section
/-!
# 係数抽出の形式 `w_a` と恒等式（第6.15節、第8.28節）

相異なる評価点 `t_h`（`h < p`）、`H_0 = ∏_h (T - t_h)`、`P_s` を `H_0 / T^{p-s}` の多項式部分とする。
`w_{a,h}` を「値の列から補間多項式（次数 `p` 未満）の `P_a` 係数を読む線形形式」の成分とする
（`wForm`）。このとき `0 ≤ l ≤ a < p`、`s < p` で
  `Σ_h w_{a,h} t_h^l P_s(t_h) = 1_{s+l=a}`（`wForm_identity`）。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Lagrange

variable {F : Type*} [Field F] {p : ℕ} (t : Fin p → F)

/- `H_0 = ∏_h (T - t_h)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def H0 : F[X] := nodal univ t

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem H0_monic : (H0 t).Monic := nodal_monic

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem H0_natDegree : (H0 t).natDegree = p := by
  rw [H0, natDegree_nodal, card_univ, Fintype.card_fin]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mod_degree_lt (g : F[X]) : (g %ₘ H0 t) = 0 ∨ (g %ₘ H0 t).natDegree < p := by
  by_cases h0 : g %ₘ H0 t = 0
  · exact Or.inl h0
  · right
    have hne : H0 t ≠ 1 := by
      intro h1
      apply h0
      rw [h1, modByMonic_one]
    have := natDegree_modByMonic_lt g (H0_monic t) hne
    rwa [H0_natDegree] at this

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_coord (g : F[X]) : ∃ c : ℕ → F,
    g %ₘ H0 t = ∑ b ∈ range p, c b • Pb (H0 t) p b ∧ ∀ b, p ≤ b → c b = 0 :=
  expand_Pb (H0 t) p (H0_monic t) (H0_natDegree t) p le_rfl _ (mod_degree_lt t g)

/- `g mod H_0` を `P_b` で展開したときの `P_a` の係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def coord (a : ℕ) (g : F[X]) : F := Classical.choose (exists_coord t g) a

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem coord_spec (g : F[X]) :
    g %ₘ H0 t = ∑ b ∈ range p, coord t b g • Pb (H0 t) p b :=
  (Classical.choose_spec (exists_coord t g)).1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem coord_eq (g : F[X]) (c : ℕ → F) (h : g %ₘ H0 t = ∑ b ∈ range p, c b • Pb (H0 t) p b) :
    ∀ a, a < p → coord t a g = c a := by
  intro a ha
  have hz : ∑ b ∈ range p, (coord t b g - c b) • Pb (H0 t) p b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← coord_spec, ← h, sub_self]
  exact sub_eq_zero.mp
    (Pb_coord_unique (H0 t) p (H0_monic t) (H0_natDegree t) p le_rfl _ hz a ha)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem coord_sum (y : Fin p → F) (g : Fin p → F[X]) :
    ∀ a, a < p → coord t a (∑ h, C (y h) * g h) = ∑ h, y h * coord t a (g h) := by
  refine coord_eq t _ (fun b => ∑ h, y h * coord t b (g h)) ?_
  have hlin : (∑ h, C (y h) * g h) %ₘ H0 t = ∑ h, y h • (g h %ₘ H0 t) := by
    have := map_sum (modByMonicHom (H0 t)) (fun h => y h • g h) Finset.univ
    simp only [modByMonicHom, LinearMap.coe_mk, AddHom.coe_mk, smul_modByMonic] at this
    simp only [C_mul']
    exact this
  rw [hlin]
  simp only [coord_spec, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mod_mod (g : F[X]) : (g %ₘ H0 t) %ₘ H0 t = g %ₘ H0 t := by
  rw [modByMonic_eq_self_iff (H0_monic t)]
  exact degree_modByMonic_lt _ (H0_monic t)

/- 補間の形式の成分 `w_{a,h}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def wForm (a : ℕ) (h : Fin p) : F := coord t a (Lagrange.basis univ t h)

variable (ht : Function.Injective t)

include ht in
/- 評価値の補間多項式は `H_0` を法とした剰余。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem interpolate_eq_mod (f : F[X]) :
    interpolate univ t (fun h => f.eval (t h)) = f %ₘ H0 t := by
  symm
  refine eq_interpolate_of_eval_eq (fun h => f.eval (t h)) ht.injOn ?_ (fun h _ => ?_)
  · rw [card_univ, Fintype.card_fin]
    rcases mod_degree_lt t f with h0 | hd
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  · conv_rhs => rw [← modByMonic_add_div f (H0 t)]
    rw [eval_add, eval_mul, H0, eval_nodal_at_node (mem_univ h), zero_mul, add_zero]

include ht in
/- **第8.28節の恒等式** `Σ_h w_{a,h} t_h^l P_s(t_h) = 1_{s+l=a}`（`l ≤ a < p`、`s < p`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wForm_identity (s l a : ℕ) (hs : s < p) (hla : l ≤ a) (ha : a < p) :
    ∑ h, wForm t a h * (t h ^ l * (Pb (H0 t) p s).eval (t h)) = if s + l = a then 1 else 0 := by
  set f : F[X] := X ^ l * Pb (H0 t) p s with hf
  have hval : ∀ h, t h ^ l * (Pb (H0 t) p s).eval (t h) = f.eval (t h) := by
    intro h; rw [hf, eval_mul, eval_pow, eval_X]
  simp only [hval, wForm]
  simp only [mul_comm (coord t a _)]
  rw [← coord_sum t _ _ a ha]
  have hint : ∑ h, C (f.eval (t h)) * Lagrange.basis univ t h =
      interpolate univ t (fun h => f.eval (t h)) := by
    rw [interpolate_apply]
  rw [hint, interpolate_eq_mod t ht]
  obtain ⟨c, hc, hca⟩ := coeff_extraction (H0 t) p (H0_monic t) (H0_natDegree t) s l a hs hla ha
  rw [coord_eq t (f %ₘ H0 t) c (by rw [mod_mod]; exact hc) a ha, hca]

end RectangularH3.DuetU2
end

/- DuetU2.DivDiff828 -/
section
/-!
# 差商の第二因子（第8.28節、第6.15節）

第8.28節：`Y_h = Σ_s c_s P_s(t_h)`、速度 `v_h = t_h^u`、対角の差商は微分値とする。このとき係数
`w_a` に対する (69) の第二因子は
  `Σ_j w_{a,j} (v_j - v_h)/(t_j - t_h) Y_j = Σ_{l=0}^{u-1} t_h^{u-1-l} c_{a-l}`（`u ≤ a + 1`）。
差商 `(t_j^u - t_h^u)/(t_j - t_h)` を等比和 `Σ_l t_j^l t_h^{u-1-l}` に直し（`divDiff_eq_geom`）、
第8.28節の恒等式 `wForm_identity` を使う（`second_factor`）。`c_s` は任意の加群の元でよい。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset

variable {F : Type*} [Field F]

open Classical in
/- 速度 `v = t^u` の差商。対角（`x = y`）は微分値 `u y^{u-1}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def divDiff (u : ℕ) (x y : F) : F :=
  if x = y then (u : F) * y ^ (u - 1) else (x ^ u - y ^ u) / (x - y)

/- 差商は等比和。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem divDiff_eq_geom (u : ℕ) (x y : F) :
    divDiff u x y = ∑ l ∈ range u, x ^ l * y ^ (u - 1 - l) := by
  unfold divDiff
  split_ifs with hxy
  · subst hxy
    rw [Finset.sum_congr rfl (fun l hl => by
      rw [← pow_add, show l + (u - 1 - l) = u - 1 by simp at hl; omega])]
    simp
  · rw [div_eq_iff (sub_ne_zero.mpr hxy), ← geom_sum₂_mul]

variable {p : ℕ} (t : Fin p → F) (ht : Function.Injective t)
variable {M : Type*} [AddCommGroup M] [Module F M]

/- 傾き `x` での第二ベクトル `Σ_{s<p} P_s(x) c_s`（追加点でも同じ式を使う）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Yat (c : ℕ → M) (x : F) : M :=
  ∑ s ∈ range p, (Pb (H0 t) p s).eval x • c s

/- `Y_j = Σ_{s<p} P_s(t_j) c_s`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Yvec (c : ℕ → M) (j : Fin p) : M := Yat t c (t j)

include ht in
/- **差商の第二因子（第8.28節）。** 評価点 `x` は任意（追加点でも成立）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem second_factor (c : ℕ → M) (u a : ℕ) (hu : u ≤ a + 1) (ha : a < p) (x : F) :
    ∑ j, wForm t a j • (divDiff u (t j) x • Yvec t c j) =
      ∑ l ∈ range u, x ^ (u - 1 - l) • c (a - l) := by
  classical
  have step1 : ∀ j : Fin p, wForm t a j • (divDiff u (t j) x • Yvec t c j) =
      ∑ l ∈ range u, ∑ s ∈ range p,
        (wForm t a j * (t j ^ l * (Pb (H0 t) p s).eval (t j)) * x ^ (u - 1 - l)) • c s := by
    intro j
    rw [divDiff_eq_geom, Yvec, Yat, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [smul_smul, smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun j _ => step1 j), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hl' : l < u := Finset.mem_range.mp hl
  rw [Finset.sum_comm]
  have hcoef : ∀ s ∈ range p,
      ∑ j, (wForm t a j * (t j ^ l * (Pb (H0 t) p s).eval (t j)) * x ^ (u - 1 - l)) • c s =
        ((if s + l = a then (1 : F) else 0) * x ^ (u - 1 - l)) • c s := by
    intro s hs
    rw [← Finset.sum_smul, ← Finset.sum_mul,
      wForm_identity t ht s l a (Finset.mem_range.mp hs) (by omega) ha]
  rw [Finset.sum_congr rfl hcoef]
  rw [Finset.sum_eq_single (a - l)]
  · rw [if_pos (by omega), one_mul]
  · intro s _ hs
    rw [if_neg (by omega), zero_mul, zero_smul]
  · intro hn
    exact absurd (Finset.mem_range.mpr (by omega)) hn

end RectangularH3.DuetU2
end

/- DuetU2.Factorization -/
section
/-!
# 検査の消滅と多項式による分解（第6.12節、第8.26節）

第24版第6.12節（第8.26節で再利用）の主張：`ℓ` 次の多項式行列 `M(T)` の行列式が相異なる根
`t_i` だけを持ち（`det M = c ∏ (T - t_i)`、`c ≠ 0`）、各根での左核が `ζ_i` で張られる一次元
空間なら、ベクトル多項式 `f` について
  「全ての `i` で `ζ_i ⬝ f(t_i) = 0`」 ⇔ 「`f = M g` となる多項式ベクトル `g` がある」。
論文の証明（余因子行列を掛けると各根で消え、各成分が `det M` で割り切れる）をそのまま形式化する。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

variable {K : Type*} [Field K]

/- 評価と行列ベクトル積の交換。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eval_mulVec {m n : Type*} [Fintype n] (M : Matrix m n K[X]) (g : n → K[X]) (t : K) :
    (fun k => ((M *ᵥ g) k).eval t) = (M.map (eval t)) *ᵥ (fun k => (g k).eval t) := by
  funext k
  have := (Polynomial.evalRingHom t).map_mulVec M g k
  simpa [coe_evalRingHom, Function.comp_def] using this

/- **第6.12節の分解定理。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem kernel_eval_iff_factor {ℓ : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin ℓ) (Fin ℓ) K[X]) (t : ι → K) (ht : Function.Injective t) (c : K)
    (hc : c ≠ 0) (hdet : M.det = C c * ∏ i, (X - C (t i)))
    (ζ : ι → Fin ℓ → K)
    (hζ : ∀ i, ζ i ᵥ* (M.map (eval (t i))) = 0)
    (hker : ∀ i (x : Fin ℓ → K), x ᵥ* (M.map (eval (t i))) = 0 → ∃ a : K, x = a • ζ i)
    (f : Fin ℓ → K[X]) :
    (∀ i, ζ i ⬝ᵥ (fun k => (f k).eval (t i)) = 0) ↔ ∃ g : Fin ℓ → K[X], f = M *ᵥ g := by
  classical
  constructor
  · intro hf
    -- h = adj(M) f は各根で消える
    set h := M.adjugate *ᵥ f with hh
    have hroot : ∀ (k : Fin ℓ) (i : ι), (h k).eval (t i) = 0 := by
      intro k i
      have e1 : (fun k => (h k).eval (t i)) =
          (M.map (eval (t i))).adjugate *ᵥ (fun k => (f k).eval (t i)) := by
        rw [hh, eval_mulVec]
        congr 1
        have := (Polynomial.evalRingHom (t i)).map_adjugate M
        simpa [RingHom.mapMatrix_apply, coe_evalRingHom] using this
      have e2 := congrFun e1 k
      rw [e2]
      -- 余因子行列の第 k 行は左核に入る
      set A := M.map (eval (t i)) with hA
      have hdetA : A.det = 0 := by
        have := (Polynomial.evalRingHom (t i)).map_det M
        rw [coe_evalRingHom, hdet] at this
        have h0 : eval (t i) (C c * ∏ j, (X - C (t j))) = 0 := by
          rw [eval_mul, eval_prod]
          refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
          simp
        rw [h0] at this
        rw [hA]
        simpa [RingHom.mapMatrix_apply, coe_evalRingHom] using this.symm
      have hrow : (fun j => A.adjugate k j) ᵥ* A = 0 := by
        have := congrArg (fun B => B k) (adjugate_mul A)
        simp only [hdetA, zero_smul] at this
        funext j
        have hj := congrFun this j
        simpa [vecMul, dotProduct, mul_apply] using hj
      obtain ⟨a, ha⟩ := hker i _ hrow
      have : (A.adjugate *ᵥ fun k => (f k).eval (t i)) k =
          (fun j => A.adjugate k j) ⬝ᵥ (fun k => (f k).eval (t i)) := rfl
      rw [this, ha, smul_dotProduct, hf i, smul_zero]
    -- よって各成分は ∏ (X - t_i) で割り切れる
    have hdvd : ∀ k, (∏ i, (X - C (t i))) ∣ h k := by
      intro k
      refine Finset.prod_dvd_of_coprime ?_ (fun i _ => ?_)
      · intro i _ j _ hij
        exact pairwise_coprime_X_sub_C ht hij
      · exact dvd_iff_isRoot.mpr (hroot k i)
    choose q hq using hdvd
    refine ⟨fun k => C c⁻¹ * q k, ?_⟩
    set P0 := ∏ i, (X - C (t i)) with hP0
    have hP00 : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (t i))
    -- M h = det M • f
    have hMh : M *ᵥ h = M.det • f := by
      rw [hh, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    have hMq : ∀ k, P0 * (M *ᵥ q) k = P0 * (C c * f k) := by
      intro k
      have e := congrFun hMh k
      have : h = fun k => P0 * q k := funext hq
      rw [this, hdet] at e
      have e' : (M *ᵥ fun k => P0 * q k) k = P0 * (M *ᵥ q) k := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [e'] at e
      rw [e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    funext k
    have e := mul_left_cancel₀ hP00 (hMq k)
    have : (M *ᵥ fun k => C c⁻¹ * q k) k = C c⁻¹ * (M *ᵥ q) k := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  · rintro ⟨g, rfl⟩ i
    rw [eval_mulVec, dotProduct_mulVec, hζ i, zero_dotProduct]

end RectangularH3.DuetU2
end

/- DuetU2.LeadingDegree -/
section
/-!
# 最高次係数による次数の評価（第6.12節末、第8.27節）

`S` を「各基底を非零倍して添字を置換で送る」行列、`D(T) = diag(T^{e_j})`（`e_j ≥ 1`）とし、
`M(T) = I + S D(T)` と置く（第6.12節・第8.26節の `J(T)` は `e_j ∈ {q, q+1}`、置換は `v` だけの巡回）。
`f = M g` で `f` の全成分の次数が `N` 未満なら、各 `j` で `deg g_j + e_j < N`
（「各列の最高次係数は独立だから」）。特に `N ≤ min e_j`（幅 `q` 以下）なら `g = 0`、従って `f = 0`。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/- 単項置換行列：`S (π j) j = β j`、他は零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def monomialMatrix (π : Equiv.Perm n) (β : n → K) : Matrix n n K :=
  Matrix.of fun i j => if i = π j then β j else 0

/- `M(T) = I + S diag(T^{e_j})`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def stripMatrix (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) : Matrix n n K[X] :=
  1 + (monomialMatrix π β).map C * diagonal (fun j => (X : K[X]) ^ e j)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem stripMatrix_mulVec_apply (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (g : n → K[X])
    (i : n) :
    (stripMatrix π β e *ᵥ g) i = g i + C (β (π.symm i)) * X ^ e (π.symm i) * g (π.symm i) := by
  simp only [stripMatrix, add_mulVec, one_mulVec, Pi.add_apply, ← mulVec_mulVec]
  congr 1
  simp only [mulVec, dotProduct, monomialMatrix, map_apply, of_apply, diagonal_apply]
  rw [Finset.sum_eq_single (π.symm i)]
  · simp only [Equiv.apply_symm_apply, if_true]
    rw [Finset.sum_eq_single (π.symm i)]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have : i ≠ π b := fun h => hb (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/- **次数の評価。** `f = M g`、`f` の全成分の次数が `N` 未満なら、`m + e_j ≥ N` の係数
`coeff (g j) m` は全て零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem coeff_eq_zero_of_strip (π : Equiv.Perm n) (β : n → K) (hβ : ∀ j, β j ≠ 0)
    (e : n → ℕ) (he : ∀ j, 1 ≤ e j) (g : n → K[X]) (N : ℕ)
    (hf : ∀ i m, N ≤ m → ((stripMatrix π β e *ᵥ g) i).coeff m = 0) :
    ∀ j m, N ≤ m + e j → (g j).coeff m = 0 := by
  classical
  -- 各成分の「ずらした次数」
  let E : n → ℕ := fun j => if g j = 0 then 0 else (g j).natDegree + e j
  by_cases hn : (Finset.univ : Finset n).Nonempty
  swap
  · intro j; exact absurd ⟨j, Finset.mem_univ j⟩ hn
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ E hn
  by_cases hsmall : E j₀ < N
  · intro j m hm
    by_cases hg : g j = 0
    · rw [hg, coeff_zero]
    · have hEj : E j = (g j).natDegree + e j := if_neg hg
      have := hj₀ j (Finset.mem_univ j)
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · replace hsmall : N ≤ E j₀ := Nat.le_of_not_lt hsmall
    by_cases hg0 : g j₀ = 0
    · have hE0 : E j₀ = 0 := if_pos hg0
      have hall : ∀ j, g j = 0 := by
        intro j
        by_contra hgj
        have := hj₀ j (Finset.mem_univ j)
        have hEj : E j = (g j).natDegree + e j := if_neg hgj
        have := he j
        omega
      intro j m _
      rw [hall j, coeff_zero]
    exfalso
    have hEj₀ : E j₀ = (g j₀).natDegree + e j₀ := if_neg hg0
    set i := π j₀ with hi
    have key := hf i (E j₀) hsmall
    rw [stripMatrix_mulVec_apply, Equiv.symm_apply_apply, coeff_add] at key
    have h1 : (g i).coeff (E j₀) = 0 := by
      by_cases hgi : g i = 0
      · rw [hgi, coeff_zero]
      · have := hj₀ i (Finset.mem_univ i)
        have hEi : E i = (g i).natDegree + e i := if_neg hgi
        have := he i
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1, zero_add, mul_assoc, coeff_C_mul, hEj₀, mul_comm (X ^ e j₀), coeff_mul_X_pow] at key
    exact (mul_ne_zero (hβ j₀) (leadingCoeff_ne_zero.mpr hg0)) key

/- 幅 `N ≤ min e_j` なら `g = 0`（「幅 q 以下の区間はすべての係数を零にする」）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eq_zero_of_strip_short (π : Equiv.Perm n) (β : n → K) (hβ : ∀ j, β j ≠ 0)
    (e : n → ℕ) (he : ∀ j, 1 ≤ e j) (g : n → K[X]) (N : ℕ) (hN : ∀ j, N ≤ e j)
    (hf : ∀ i m, N ≤ m → ((stripMatrix π β e *ᵥ g) i).coeff m = 0) : g = 0 := by
  funext j
  ext m
  rw [Pi.zero_apply, coeff_zero]
  exact coeff_eq_zero_of_strip π β hβ e he g N hf j m (by have := hN j; omega)

end RectangularH3.DuetU2
end

/- DuetU2.Strip -/
section
/-!
# 区間の帰納法（第6.13節、第8.27節）

`p = qℓ + v`（`v < ℓ`、`q ≥ 2`）。長さ `ℓ` の列 `X_0, X_1, …` を並べたマスを左から長さ `p` の
区間に切る。区間 `m` は第 `c_m = ⌊mp/ℓ⌋` 列の第 `o_m = mp mod ℓ` 行から始まる。
`J(T) = I + S diag(T^q I_{ℓ-v}, T^{q+1} I_v)`（`S` は非零倍を伴い添字を `v` だけ巡回）とし、
各区間で「理想的な検査」`F_m(T) = Σ_t T^t X_{c_m+t}` が `J(T) G(T)` と書けるとする。
このとき、区間で覆われないマスの座標が全て零なら全ての列は零（`strip_zero`）。
すなわち解は覆われないマスの座標で決まり、解の次元は `Kℓ - (区間の総マス数)` 以下である。
第8.27節（`q=2` も含む）の (一)(二)(三) の場合分けをそのまま Lean で行う。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

variable {K : Type*} [Field K]

section Shift

/- 添字を `v` だけ巡回させる置換。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def shiftPerm (ℓ v : ℕ) (hv : v < ℓ) : Equiv.Perm (Fin ℓ) where
  toFun j := if h : (j : ℕ) + v < ℓ then ⟨j + v, h⟩ else ⟨j + v - ℓ, by omega⟩
  invFun i := if h : v ≤ (i : ℕ) then ⟨i - v, by omega⟩ else ⟨i + ℓ - v, by omega⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    split_ifs with h1 h2 h2 <;> (try simp only at h1 h2 ⊢) <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    split_ifs with h1 h2 h2 <;> (try simp only at h1 h2 ⊢) <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem shiftPerm_symm_val (ℓ v : ℕ) (hv : v < ℓ) (i : Fin ℓ) :
    ((shiftPerm ℓ v hv).symm i : ℕ) = if v ≤ (i : ℕ) then i - v else i + ℓ - v := by
  show ((shiftPerm ℓ v hv).invFun i : ℕ) = _
  simp only [shiftPerm]
  split_ifs <;> rfl

end Shift

/- 指数 `e_j = q`（先頭 `ℓ - v` 座標 = `U`）、`q + 1`（末尾 `v` 座標 = `W`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def stripExp (ℓ v q : ℕ) (j : Fin ℓ) : ℕ := if (j : ℕ) < ℓ - v then q else q + 1

/- 第6.12節・第8.26節の行列 `J(T)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Jmat (ℓ v q : ℕ) (hv : v < ℓ) (β : Fin ℓ → K) : Matrix (Fin ℓ) (Fin ℓ) K[X] :=
  stripMatrix (shiftPerm ℓ v hv) β (stripExp ℓ v q)

/- 区間の係数方程式：`(J G)_i` の `t` 次係数は `t < w` なら `Y t i`、それ以外は零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def IntervalEq (ℓ v q : ℕ) (hv : v < ℓ) (β : Fin ℓ → K) (G : Fin ℓ → K[X])
    (Y : ℕ → Fin ℓ → K) (w : ℕ) : Prop :=
  ∀ i t, ((Jmat ℓ v q hv β *ᵥ G) i).coeff t = if t < w then Y t i else 0

section Interval

variable {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K) (hβ : ∀ j, β j ≠ 0)

/- 係数の一般式。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem interval_coeff (G : Fin ℓ → K[X]) (i : Fin ℓ) (t : ℕ) :
    ((Jmat ℓ v q hv β *ᵥ G) i).coeff t = (G i).coeff t +
      β ((shiftPerm ℓ v hv).symm i) *
        (if stripExp ℓ v q ((shiftPerm ℓ v hv).symm i) ≤ t then
          (G ((shiftPerm ℓ v hv).symm i)).coeff (t - stripExp ℓ v q ((shiftPerm ℓ v hv).symm i))
        else 0) := by
  rw [Jmat, stripMatrix_mulVec_apply, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

include hv hq hβ in
/- 次数の制約（`N = w` に対する第6.12節末の評価）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem interval_deg {G : Fin ℓ → K[X]} {Y : ℕ → Fin ℓ → K} {w : ℕ}
    (h : IntervalEq ℓ v q hv β G Y w) : ∀ j m, w ≤ m + stripExp ℓ v q j → (G j).coeff m = 0 := by
  refine coeff_eq_zero_of_strip (shiftPerm ℓ v hv) β hβ (stripExp ℓ v q) (fun j => ?_) G w
    (fun i m hm => ?_)
  · unfold stripExp; split_ifs <;> omega
  · have := h i m; rw [if_neg (by omega)] at this; exact this

include hv hq hβ in
/- 場合 (一)(二)：`o + v ≤ ℓ`、幅 `q + 1`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem interval_A {G : Fin ℓ → K[X]} {Y : ℕ → Fin ℓ → K} {o : ℕ}
    (h : IntervalEq ℓ v q hv β G Y (q + 1)) (_hov : o + v ≤ ℓ) (hY0 : ∀ i : Fin ℓ, (i : ℕ) < o → Y 0 i = 0) :
    (∀ t, 0 < t → t < q → Y t = 0) ∧
    (∀ i : Fin ℓ, (i : ℕ) < o + v → Y q i = 0) ∧
    (Y q = 0 → Y 0 = 0) := by
  classical
  have hdeg := interval_deg hv hq β hβ h
  -- U 成分は定数、W 成分は零
  have hU : ∀ j : Fin ℓ, ∀ m, 1 ≤ m → (G j).coeff m = 0 := by
    intro j m hm; apply hdeg; unfold stripExp; split_ifs <;> omega
  have hW : ∀ j : Fin ℓ, ℓ - v ≤ (j : ℕ) → ∀ m, (G j).coeff m = 0 := by
    intro j hj m; apply hdeg; unfold stripExp; rw [if_neg (by omega)]; omega
  have eY : ∀ t i, t < q + 1 → Y t i = ((Jmat ℓ v q hv β *ᵥ G) i).coeff t := by
    intro t i ht; rw [h i t, if_pos ht]
  have hE : ∀ j, q ≤ stripExp ℓ v q j := by intro j; unfold stripExp; split_ifs <;> omega
  -- Y 0 = G.coeff 0
  have Y0 : ∀ i, Y 0 i = (G i).coeff 0 := by
    intro i; rw [eY 0 i (by omega), interval_coeff hv β, if_neg (by have := hE ((shiftPerm ℓ v hv).symm i); omega)]
    simp
  -- Y q の式
  have Yq : ∀ i, Y q i = β ((shiftPerm ℓ v hv).symm i) *
      (if ((shiftPerm ℓ v hv).symm i : ℕ) < ℓ - v then (G ((shiftPerm ℓ v hv).symm i)).coeff 0 else 0) := by
    intro i
    rw [eY q i (by omega), interval_coeff hv β, hU i q (by omega), zero_add]
    congr 1
    unfold stripExp
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  refine ⟨fun t ht0 htq => ?_, fun i hi => ?_, fun hq0 => ?_⟩
  · funext i
    rw [eY t i (by omega), interval_coeff hv β, hU i t ht0,
      if_neg (by have := hE ((shiftPerm ℓ v hv).symm i); omega)]
    simp
  · rw [Yq]
    split_ifs with hU'
    · rw [← Y0, hY0 _ ?_, mul_zero]
      rw [shiftPerm_symm_val ℓ v hv] at hU' ⊢
      split_ifs at hU' ⊢ with hvi <;> omega
    · simp
  · funext j
    by_cases hj : (j : ℕ) < ℓ - v
    · have := congrFun hq0 ((shiftPerm ℓ v hv) j)
      rw [Yq, Equiv.symm_apply_apply, if_pos hj] at this
      rw [Y0]
      exact (mul_eq_zero.mp this).resolve_left (hβ j)
    · rw [Y0, hW j (by omega)]; rfl

include hv hq hβ in
/- 場合 (三)：`o + v > ℓ`、幅 `q + 2`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem interval_B {G : Fin ℓ → K[X]} {Y : ℕ → Fin ℓ → K} {o : ℕ}
    (h : IntervalEq ℓ v q hv β G Y (q + 2)) (hov : ℓ < o + v) (ho : o ≤ ℓ)
    (hY0 : ∀ i : Fin ℓ, (i : ℕ) < o → Y 0 i = 0) :
    (∀ t, 2 ≤ t → t ≤ q → Y t = 0) ∧
    (∀ i : Fin ℓ, (i : ℕ) < o + v - ℓ → Y (q + 1) i = 0) ∧
    (Y (q + 1) = 0 → Y 0 = 0 ∧ Y 1 = 0) := by
  classical
  have hdeg := interval_deg hv hq β hβ h
  have hU2 : ∀ j : Fin ℓ, ∀ m, 2 ≤ m → (G j).coeff m = 0 := by
    intro j m hm; apply hdeg; unfold stripExp; split_ifs <;> omega
  have hW1 : ∀ j : Fin ℓ, ℓ - v ≤ (j : ℕ) → ∀ m, 1 ≤ m → (G j).coeff m = 0 := by
    intro j hj m hm; apply hdeg; unfold stripExp; rw [if_neg (by omega)]; omega
  have eY : ∀ t i, t < q + 2 → Y t i = ((Jmat ℓ v q hv β *ᵥ G) i).coeff t := by
    intro t i ht; rw [h i t, if_pos ht]
  have hE : ∀ j, q ≤ stripExp ℓ v q j := by intro j; unfold stripExp; split_ifs <;> omega
  have Ylow : ∀ t i, t < q → Y t i = (G i).coeff t := by
    intro t i ht
    rw [eY t i (by omega), interval_coeff hv β,
      if_neg (by have := hE ((shiftPerm ℓ v hv).symm i); omega)]
    simp
  -- U 成分の定数項は零
  have hU0 : ∀ j : Fin ℓ, (j : ℕ) < ℓ - v → (G j).coeff 0 = 0 := by
    intro j hj; rw [← Ylow 0 j (by omega)]; exact hY0 j (by omega)
  have Yq1 : ∀ i, Y (q + 1) i = β ((shiftPerm ℓ v hv).symm i) *
      (if ((shiftPerm ℓ v hv).symm i : ℕ) < ℓ - v then (G ((shiftPerm ℓ v hv).symm i)).coeff 1
        else (G ((shiftPerm ℓ v hv).symm i)).coeff 0) := by
    intro i
    rw [eY (q + 1) i (by omega), interval_coeff hv β, hU2 i (q + 1) (by omega), zero_add]
    congr 1
    unfold stripExp
    split_ifs <;> (congr 1; omega)
  refine ⟨fun t ht2 htq => ?_, fun i hi => ?_, fun h0 => ?_⟩
  · funext i
    rcases Nat.lt_or_ge t q with htq' | htq'
    · rw [Ylow t i htq', hU2 i t ht2]; rfl
    · have htq'' : t = q := le_antisymm htq htq'
      subst htq''
      rw [eY t i (by omega), interval_coeff hv β, hU2 i t ht2, zero_add]
      have hz : (if stripExp ℓ v t ((shiftPerm ℓ v hv).symm i) ≤ t then
          (G ((shiftPerm ℓ v hv).symm i)).coeff (t - stripExp ℓ v t ((shiftPerm ℓ v hv).symm i))
          else 0) = 0 := by
        unfold stripExp
        split_ifs with h1 <;>
          first | (rw [Nat.sub_self]; exact hU0 _ h1) | rfl | (exfalso; omega)
      rw [hz, mul_zero]; rfl
  · rw [Yq1]
    have hlt : (i : ℕ) < v := by omega
    have hs : ((shiftPerm ℓ v hv).symm i : ℕ) = i + ℓ - v := by
      rw [shiftPerm_symm_val ℓ v hv, if_neg (by omega)]
    rw [if_neg (by omega), ← Ylow 0 _ (by omega), hY0 _ (by omega), mul_zero]
  · have hG : ∀ j, (G j).coeff 0 = 0 ∧ (G j).coeff 1 = 0 := by
      intro j
      have := congrFun h0 ((shiftPerm ℓ v hv) j)
      rw [Yq1, Equiv.symm_apply_apply] at this
      have hz := (mul_eq_zero.mp this).resolve_left (hβ j)
      by_cases hj : (j : ℕ) < ℓ - v
      · rw [if_pos hj] at hz; exact ⟨hU0 j hj, hz⟩
      · rw [if_neg hj] at hz; exact ⟨hz, hW1 j (by omega) 1 le_rfl⟩
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · rw [Ylow 0 j (by omega)]; exact (hG j).1
    · rw [Ylow 1 j (by omega)]; exact (hG j).2

include hq hβ in
/- `v = 0`、`o = 0`、幅 `q`：全ての係数が零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem interval_zero {G : Fin ℓ → K[X]} {Y : ℕ → Fin ℓ → K}
    (h : IntervalEq ℓ v q hv β G Y q) : ∀ t, t < q → Y t = 0 := by
  have hG : G = 0 := by
    refine eq_zero_of_strip_short (shiftPerm ℓ v hv) β hβ (stripExp ℓ v q) (fun j => ?_) G q
      (fun j => ?_) (fun i m hm => ?_)
    · unfold stripExp; split_ifs <;> omega
    · unfold stripExp; split_ifs <;> omega
    · have := h i m; rw [if_neg (by omega)] at this; exact this
  intro t ht
  funext i
  have := h i t
  rw [if_pos ht, hG] at this
  simpa using this.symm

end Interval

/-! ## 全区間 -/

/- 区間 `m` の開始列と開始行、幅。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def startCol (ℓ p m : ℕ) : ℕ := m * p / ℓ
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def startRow (ℓ p m : ℕ) : ℕ := m * p % ℓ
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def width (ℓ v q o : ℕ) : ℕ := if o + v = 0 then q else if o + v ≤ ℓ then q + 1 else q + 2

/- 区間 `m` の理想的な検査が `J G` と書けること。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def StripCond (ℓ v q : ℕ) (hv : v < ℓ) (β : Fin ℓ → K) (X : ℕ → Fin ℓ → K) (m : ℕ) : Prop :=
  ∃ G : Fin ℓ → K[X], IntervalEq ℓ v q hv β G
    (fun t => X (startCol ℓ (q * ℓ + v) m + t)) (width ℓ v q (startRow ℓ (q * ℓ + v) m))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem next_start {ℓ v q m : ℕ} (hℓ : 0 < ℓ) (hv : v < ℓ) :
    let c := startCol ℓ (q * ℓ + v) m
    let o := startRow ℓ (q * ℓ + v) m
    (o + v < ℓ → startCol ℓ (q * ℓ + v) (m + 1) = c + q ∧
        startRow ℓ (q * ℓ + v) (m + 1) = o + v) ∧
    (ℓ ≤ o + v → startCol ℓ (q * ℓ + v) (m + 1) = c + q + 1 ∧
        startRow ℓ (q * ℓ + v) (m + 1) = o + v - ℓ) := by
  intro c o
  have hdiv : m * (q * ℓ + v) = ℓ * c + o := (Nat.div_add_mod _ _).symm
  have ho : o < ℓ := Nat.mod_lt _ hℓ
  have hsucc : (m + 1) * (q * ℓ + v) = ℓ * (c + q) + (o + v) := by
    rw [add_mul, one_mul, hdiv]; ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold startCol startRow
    rw [hsucc]
    constructor
    · rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt h, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · have hsucc' : (m + 1) * (q * ℓ + v) = ℓ * (c + q + 1) + (o + v - ℓ) := by
      rw [hsucc]; zify [h]; ring
    unfold startCol startRow
    rw [hsucc']
    constructor
    · rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt (by omega), add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/- **区間の帰納法（第6.13節・第8.27節）。** `nI` 個の区間の条件が全て成り立ち、
覆われないマス（通し番号 `nI·p` 以上）の座標が全て零なら、全ての列は零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_zero {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcond : ∀ m, m < nI → StripCond ℓ v q hv β X m)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) :
    ∀ c, X c = 0 := by
  classical
  have hℓ : 0 < ℓ := by omega
  set p := q * ℓ + v with hp
  -- 前向きの不変量：開始列の先頭 o_m 行は零
  have fwd : ∀ m, m ≤ nI → ∀ i : Fin ℓ, (i : ℕ) < startRow ℓ p m →
      X (startCol ℓ p m) i = 0 := by
    intro m
    induction m with
    | zero => intro _ i hi; simp [startRow] at hi
    | succ m ih =>
      intro hm i hi
      have ih' := ih (by omega)
      obtain ⟨G, hG⟩ := hcond m (by omega)
      have ho : startRow ℓ p m < ℓ := Nat.mod_lt _ hℓ
      obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
      rw [← hp] at hA hB
      by_cases hlt : startRow ℓ p m + v < ℓ
      · obtain ⟨hc, hr⟩ := hA hlt
        rw [hr] at hi
        by_cases h0 : startRow ℓ p m + v = 0
        · omega
        · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
            unfold width; rw [if_neg h0, if_pos hlt.le]
          rw [hw] at hG
          have := (interval_A hv hq β hβ hG hlt.le (fun i hi => ih' i hi)).2.1 i hi
          rw [hc]; exact this
      · obtain ⟨hc, hr⟩ := hB (by omega)
        rw [hr] at hi
        by_cases heq : startRow ℓ p m + v = ℓ
        · omega
        · have hw : width ℓ v q (startRow ℓ p m) = q + 2 := by
            unfold width; rw [if_neg (by omega), if_neg (by omega)]
          rw [hw] at hG
          have := (interval_B hv hq β hβ hG (by omega) ho.le (fun i hi => ih' i hi)).2.1 i hi
          rw [hc]; exact this
  -- 後ろ向き：第 c_m 列以降は全て零
  have bwd : ∀ k, k ≤ nI → ∀ c, startCol ℓ p (nI - k) ≤ c → X c = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ c hc
      funext i
      simp only [Nat.sub_zero] at hc
      by_cases hci : c = startCol ℓ p nI
      · subst hci
        by_cases hi : (i : ℕ) < startRow ℓ p nI
        · exact fwd nI le_rfl i hi
        · apply hout
          have := Nat.div_add_mod (nI * p) ℓ
          unfold startCol startRow at *
          nlinarith [Nat.mul_comm ℓ (nI * p / ℓ)]
      · apply hout
        have h1 := Nat.div_add_mod (nI * p) ℓ
        have h2 : nI * p % ℓ < ℓ := Nat.mod_lt _ hℓ
        have h3 : startCol ℓ p nI + 1 ≤ c := by omega
        unfold startCol at h3
        nlinarith [Nat.mul_comm ℓ (nI * p / ℓ)]
    | succ k ih =>
      intro hk c hc
      set m := nI - (k + 1) with hm
      have hm1 : nI - k = m + 1 := by omega
      have ih' := ih (by omega)
      rw [hm1] at ih'
      by_cases hcn : startCol ℓ p (m + 1) ≤ c
      · exact ih' c hcn
      · push Not at hcn
        obtain ⟨G, hG⟩ := hcond m (by omega)
        have ho : startRow ℓ p m < ℓ := Nat.mod_lt _ hℓ
        have hY0 := fwd m (by omega)
        obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
        rw [← hp] at hA hB
        obtain ⟨t, rfl⟩ : ∃ t, c = startCol ℓ p m + t := ⟨c - startCol ℓ p m, by omega⟩
        by_cases hlt : startRow ℓ p m + v < ℓ
        · obtain ⟨hcol, -⟩ := hA hlt
          rw [hcol] at hcn ih'
          have htq : t < q := by omega
          by_cases h0 : startRow ℓ p m + v = 0
          · have hw : width ℓ v q (startRow ℓ p m) = q := by unfold width; rw [if_pos h0]
            rw [hw] at hG
            exact interval_zero hv hq β hβ hG t htq
          · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
              unfold width; rw [if_neg h0, if_pos hlt.le]
            rw [hw] at hG
            have hA' := interval_A hv hq β hβ hG hlt.le (fun i hi => hY0 i hi)
            have hYq : (fun t => X (startCol ℓ p m + t)) q = 0 := ih' _ le_rfl
            rcases Nat.eq_zero_or_pos t with ht0 | ht0
            · subst ht0; exact hA'.2.2 hYq
            · exact hA'.1 t ht0 htq
        · obtain ⟨hcol, -⟩ := hB (by omega)
          rw [hcol] at hcn ih'
          have htq : t ≤ q := by omega
          by_cases heq : startRow ℓ p m + v = ℓ
          · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
              unfold width; rw [if_neg (by omega), if_pos (by omega)]
            rw [hw] at hG
            have hA' := interval_A hv hq β hβ hG (by omega) (fun i hi => hY0 i hi)
            have hYq : (fun t => X (startCol ℓ p m + t)) q = 0 := by
              funext i; exact hA'.2.1 i (by omega)
            rcases Nat.eq_zero_or_pos t with ht0 | ht0
            · subst ht0; exact hA'.2.2 hYq
            · rcases Nat.lt_or_ge t q with h1 | h1
              · exact hA'.1 t ht0 h1
              · have : t = q := le_antisymm htq h1
                subst this; exact hYq
          · have hw : width ℓ v q (startRow ℓ p m) = q + 2 := by
              unfold width; rw [if_neg (by omega), if_neg (by omega)]
            rw [hw] at hG
            have hB' := interval_B hv hq β hβ hG (by omega) ho.le (fun i hi => hY0 i hi)
            have hYq1 : (fun t => X (startCol ℓ p m + t)) (q + 1) = 0 := ih' _ le_rfl
            have h01 := hB'.2.2 hYq1
            rcases Nat.lt_or_ge t 2 with h2 | h2
            · interval_cases t
              · exact h01.1
              · exact h01.2
            · exact hB'.1 t h2 htq
  intro c
  have := bwd nI le_rfl c
  simp [startCol] at this
  exact this

/-! ## 評価の形での結論 -/

/- 区間の理想的な検査の多項式 `F(T) = Σ_{t<w} T^t X_{c+t}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Fpoly {ℓ : ℕ} (X : ℕ → Fin ℓ → K) (c w : ℕ) : Fin ℓ → K[X] :=
  fun i => ∑ t ∈ Finset.range w, C (X (c + t) i) * Polynomial.X ^ t

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Fpoly_coeff {ℓ : ℕ} (X : ℕ → Fin ℓ → K) (c w : ℕ) (i : Fin ℓ) (k : ℕ) :
    (Fpoly X c w i).coeff k = if k < w then X (c + k) i else 0 := by
  classical
  simp only [Fpoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/- **評価の形の区間定理。** `det J = c ∏ (T - t_i)`（相異なる根）で各根の左核が `ζ_i` で
張られるとき、各区間で全ての `i` について `ζ_i ⬝ F_m(t_i) = 0`、かつ覆われないマスが零なら、
全ての列は零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_zero_of_eval {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) {ι : Type*} [Fintype ι] (t : ι → K) (ht : Function.Injective t)
    (c : K) (hc : c ≠ 0) (hdet : (Jmat ℓ v q hv β).det = C c * ∏ i, (Polynomial.X - C (t i)))
    (ζ : ι → Fin ℓ → K)
    (hζ : ∀ i, ζ i ᵥ* ((Jmat ℓ v q hv β).map (eval (t i))) = 0)
    (hker : ∀ i (x : Fin ℓ → K), x ᵥ* ((Jmat ℓ v q hv β).map (eval (t i))) = 0 →
      ∃ a : K, x = a • ζ i)
    (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcheck : ∀ m, m < nI → ∀ i, ζ i ⬝ᵥ (fun k => (Fpoly X (startCol ℓ (q * ℓ + v) m)
      (width ℓ v q (startRow ℓ (q * ℓ + v) m)) k).eval (t i)) = 0)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) :
    ∀ c, X c = 0 := by
  refine strip_zero hv hq β hβ X nI (fun m hm => ?_) hout
  obtain ⟨G, hG⟩ := (kernel_eval_iff_factor _ t ht c hc hdet ζ hζ hker _).mp (hcheck m hm)
  refine ⟨G, fun i k => ?_⟩
  rw [← hG, Fpoly_coeff]

end RectangularH3.DuetU2
end

/- DuetU2.StripCarry -/
section
/-!
# 区間定理の繰り越し版（第8.28節の帰納）

第8.28節では極限の差商区間の検査に、同じ連なりの前区間の「末尾の一つ前の係数」が一項だけ
余る。第8.27節によれば、前区間で理想の検査が成り立てばその係数は零なので、余分な項は消える。

ここではこの帰納を抽象的に示す。各区間 `m` の検査が「それより前の全区間の末尾の一つ前の列が
零なら理想の検査が成り立つ」という形で与えられれば、全区間で理想の検査が成り立ち、
覆われないマスが零なら全列が零になる（`strip_zero_carry`、`strip_zero_carry_of_eval`）。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix

variable {K : Type*} [Field K]

/- 区間 `m` の末尾の一つ前の列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def penultCol (ℓ v q m : ℕ) : ℕ :=
  startCol ℓ (q * ℓ + v) m + width ℓ v q (startRow ℓ (q * ℓ + v) m) - 2

/- 前向きの不変量：先行する区間の条件から、開始列の先頭 `o_m` 行は零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_fwd {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (M : ℕ)
    (hcond : ∀ m, m < M → StripCond ℓ v q hv β X m) :
    ∀ m, m ≤ M → ∀ i : Fin ℓ, (i : ℕ) < startRow ℓ (q * ℓ + v) m →
      X (startCol ℓ (q * ℓ + v) m) i = 0 := by
  classical
  have hℓ : 0 < ℓ := by omega
  set p := q * ℓ + v with hp
  intro m
  induction m with
  | zero => intro _ i hi; simp [startRow] at hi
  | succ m ih =>
    intro hm i hi
    have ih' := ih (by omega)
    obtain ⟨G, hG⟩ := hcond m (by omega)
    obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
    rw [← hp] at hA hB
    have ho : startRow ℓ p m < ℓ := Nat.mod_lt _ hℓ
    by_cases hlt : startRow ℓ p m + v < ℓ
    · obtain ⟨hc, hr⟩ := hA hlt
      rw [hr] at hi
      by_cases h0 : startRow ℓ p m + v = 0
      · omega
      · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
          unfold width; rw [if_neg h0, if_pos hlt.le]
        rw [hw] at hG
        rw [hc]; exact (interval_A hv hq β hβ hG hlt.le (fun i hi => ih' i hi)).2.1 i hi
    · obtain ⟨hc, hr⟩ := hB (by omega)
      rw [hr] at hi
      by_cases heq : startRow ℓ p m + v = ℓ
      · omega
      · have hw : width ℓ v q (startRow ℓ p m) = q + 2 := by
          unfold width; rw [if_neg (by omega), if_neg (by omega)]
        rw [hw] at hG
        rw [hc]; exact (interval_B hv hq β hβ hG (by omega) ho.le (fun i hi => ih' i hi)).2.1 i hi

/- 第8.27節：区間 `m` とそれ以前で理想の検査が成り立てば、`m` の末尾の一つ前の列は零。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_penult {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (m : ℕ)
    (hcond : ∀ m', m' ≤ m → StripCond ℓ v q hv β X m') :
    X (penultCol ℓ v q m) = 0 := by
  classical
  have hℓ : 0 < ℓ := by omega
  set p := q * ℓ + v with hp
  have hY0 := strip_fwd hv hq β hβ X (m + 1) (fun m' hm' => hcond m' (by omega)) m (by omega)
  rw [← hp] at hY0
  obtain ⟨G, hG⟩ := hcond m le_rfl
  rw [← hp] at hG
  have ho : startRow ℓ p m < ℓ := Nat.mod_lt _ hℓ
  unfold penultCol
  rw [← hp]
  by_cases h0 : startRow ℓ p m + v = 0
  · have hw : width ℓ v q (startRow ℓ p m) = q := by unfold width; rw [if_pos h0]
    rw [hw] at hG ⊢
    have := interval_zero hv hq β hβ hG (q - 2) (by omega)
    simpa [show startCol ℓ p m + q - 2 = startCol ℓ p m + (q - 2) by omega] using this
  · by_cases hle : startRow ℓ p m + v ≤ ℓ
    · have hw : width ℓ v q (startRow ℓ p m) = q + 1 := by
        unfold width; rw [if_neg h0, if_pos hle]
      rw [hw] at hG ⊢
      have := (interval_A hv hq β hβ hG hle (fun i hi => hY0 i hi)).1 (q - 1) (by omega) (by omega)
      simpa [show startCol ℓ p m + (q + 1) - 2 = startCol ℓ p m + (q - 1) by omega] using this
    · have hw : width ℓ v q (startRow ℓ p m) = q + 2 := by
        unfold width; rw [if_neg h0, if_neg hle]
      rw [hw] at hG ⊢
      have := (interval_B hv hq β hβ hG (by omega) ho.le (fun i hi => hY0 i hi)).1 q hq le_rfl
      simpa [show startCol ℓ p m + (q + 2) - 2 = startCol ℓ p m + q by omega] using this

/- **繰り越し版の区間定理。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_zero_carry {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcond : ∀ m, m < nI → (∀ m', m' < m → X (penultCol ℓ v q m') = 0) →
      StripCond ℓ v q hv β X m)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) :
    ∀ c, X c = 0 := by
  have hall : ∀ m, m < nI → StripCond ℓ v q hv β X m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      exact hcond m hm (fun m' hm' =>
        strip_penult hv hq β hβ X m' (fun m'' hm'' => ih m'' (by omega) (by omega)))
  exact strip_zero hv hq β hβ X nI hall hout

/- **評価の形の繰り越し版。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_zero_carry_of_eval {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) (β : Fin ℓ → K)
    (hβ : ∀ j, β j ≠ 0) {ι : Type*} [Fintype ι] (t : ι → K) (ht : Function.Injective t)
    (c : K) (hc : c ≠ 0) (hdet : (Jmat ℓ v q hv β).det = C c * ∏ i, (Polynomial.X - C (t i)))
    (ζ : ι → Fin ℓ → K)
    (hζ : ∀ i, ζ i ᵥ* ((Jmat ℓ v q hv β).map (eval (t i))) = 0)
    (hker : ∀ i (x : Fin ℓ → K), x ᵥ* ((Jmat ℓ v q hv β).map (eval (t i))) = 0 →
      ∃ a : K, x = a • ζ i)
    (X : ℕ → Fin ℓ → K) (nI : ℕ)
    (hcheck : ∀ m, m < nI → (∀ m', m' < m → X (penultCol ℓ v q m') = 0) →
      ∀ i, ζ i ⬝ᵥ (fun k => (Fpoly X (startCol ℓ (q * ℓ + v) m)
        (width ℓ v q (startRow ℓ (q * ℓ + v) m)) k).eval (t i)) = 0)
    (hout : ∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) :
    ∀ c, X c = 0 := by
  refine strip_zero_carry hv hq β hβ X nI (fun m hm hpen => ?_) hout
  obtain ⟨G, hG⟩ := (kernel_eval_iff_factor _ t ht c hc hdet ζ hζ hker _).mp (hcheck m hm hpen)
  refine ⟨G, fun i k => ?_⟩
  rw [← hG, Fpoly_coeff]

end RectangularH3.DuetU2
end

/- DuetU2.Combin85 -/
section
/-!
# 第8.28節の区間と指数の組合せ（補題8.5、P ≥ 2l）

`P = qℓ + v` マスの区間を列の長さ `ℓ` で左から切ったときの開始列 `sc m`、開始行 `o m`、
幅 `w m` について、第8.28節の指数の割り当てに必要な整数の事実をまとめる。

* `next_col`：`sc (m+1) + [o (m+1) ≠ 0] = sc m + w m`（切れ目が列の途中なら同じ列を共有）。
* `ceil_eq`：`sc m + w m = ⌈(m+1)P/ℓ⌉`。
* 連なりの冪 `ddPow`：列 `col` より右から始まる「列頭で始まる差商区間」の数に 1 を足したもの。
  区間内では一定（`ddPow_in`）、区間の直前の列では、列の途中で始まる区間なら同じ
  （`ddPow_prev_ne`）、列頭で始まる区間なら 1 大きい（`ddPow_prev_eq`）。
* `card_covered`：`c ℓ + i < N` を満たすマスの数は `min (Kℓ) N`。
-/

namespace RectangularH3.DuetU2

section

variable {ℓ v q : ℕ}


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startRow_lt (hℓ : 0 < ℓ) (m : ℕ) : (startRow ℓ (q * ℓ + v) m) < ℓ := Nat.mod_lt _ hℓ

/- 次の区間の開始列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem next_col (hv : v < ℓ) (m : ℕ) :
    (startCol ℓ (q * ℓ + v) (m + 1)) + (if (startRow ℓ (q * ℓ + v) (m + 1)) = 0 then 0 else 1) = (startCol ℓ (q * ℓ + v) m) + (width ℓ v q (startRow ℓ (q * ℓ + v) m)) := by
  have hℓ : 0 < ℓ := by omega
  have ho := startRow_lt (v := v) (q := q) hℓ m
  obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
  by_cases hlt : (startRow ℓ (q * ℓ + v) m) + v < ℓ
  · obtain ⟨hc, hr⟩ := hA hlt
    rw [hc, hr]; unfold width
    by_cases h0 : (startRow ℓ (q * ℓ + v) m) + v = 0
    · rw [if_pos h0, if_pos h0]; omega
    · rw [if_neg h0, if_neg h0, if_pos hlt.le]; omega
  · obtain ⟨hc, hr⟩ := hB (by omega)
    rw [hc, hr]; unfold width
    by_cases heq : (startRow ℓ (q * ℓ + v) m) + v = ℓ
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem width_ge (o : ℕ) : q ≤ width ℓ v q o := by unfold width; split_ifs <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem width_le (o : ℕ) : width ℓ v q o ≤ q + 2 := by unfold width; split_ifs <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem width_pos_v (hv0 : 0 < v) (o : ℕ) : q + 1 ≤ width ℓ v q o := by
  unfold width; split_ifs <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startRow_v0 (m : ℕ) : startRow ℓ (q * ℓ + 0) m = 0 := by
  unfold startRow
  rw [add_zero, show m * (q * ℓ) = ℓ * (m * q) by ring, Nat.mul_mod_right]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem width_v0 (m : ℕ) : width ℓ 0 q (startRow ℓ (q * ℓ + 0) m) = q := by
  rw [startRow_v0]; unfold width; simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startCol_zero : (startCol ℓ (q * ℓ + v) 0) = 0 := by simp [startCol]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startCol_succ_ge (hv : v < ℓ) (hq : 1 ≤ q) (m : ℕ) : (startCol ℓ (q * ℓ + v) m) + 1 ≤ (startCol ℓ (q * ℓ + v) (m + 1)) := by
  have hℓ : 0 < ℓ := by omega
  obtain ⟨hA, hB⟩ := next_start (q := q) (m := m) hℓ hv
  by_cases hlt : (startRow ℓ (q * ℓ + v) m) + v < ℓ
  · rw [(hA hlt).1]; omega
  · rw [(hB (by omega)).1]; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startCol_lt (hv : v < ℓ) (hq : 1 ≤ q) {m m' : ℕ} (h : m < m') : (startCol ℓ (q * ℓ + v) m) < (startCol ℓ (q * ℓ + v) m') := by
  induction m' with
  | zero => omega
  | succ k ih =>
    have := startCol_succ_ge hv hq k
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have := ih h'; omega
    · subst h'; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startCol_le (hv : v < ℓ) (hq : 1 ≤ q) {m m' : ℕ} (h : m ≤ m') : (startCol ℓ (q * ℓ + v) m) ≤ (startCol ℓ (q * ℓ + v) m') := by
  rcases Nat.lt_or_eq_of_le h with h' | h'
  · exact (startCol_lt hv hq h').le
  · rw [h']

/- 床と余りから天井へ。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem div_add_ite (N ℓ : ℕ) (hℓ : 0 < ℓ) :
    N / ℓ + (if N % ℓ = 0 then 0 else 1) = (N + ℓ - 1) / ℓ := by
  have h := Nat.div_add_mod N ℓ
  have hb := Nat.mod_lt N hℓ
  have hN : N + ℓ - 1 = ℓ * (N / ℓ) + (N % ℓ + ℓ - 1) := by omega
  have key : (N % ℓ + ℓ - 1) / ℓ = if N % ℓ = 0 then 0 else 1 := by
    split_ifs with hb0
    · rw [hb0]; exact Nat.div_eq_of_lt (by omega)
    · apply Nat.div_eq_of_lt_le <;> omega
  rw [hN, Nat.mul_add_div hℓ, key]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ceil_eq (hv : v < ℓ) (m : ℕ) :
    (startCol ℓ (q * ℓ + v) m) + (width ℓ v q (startRow ℓ (q * ℓ + v) m)) = ((m + 1) * (q * ℓ + v) + ℓ - 1) / ℓ := by
  have hℓ : 0 < ℓ := by omega
  rw [← next_col hv m, ← div_add_ite _ ℓ hℓ]
  rfl

/-! ### 連なりの冪 -/

/- 列 `col` の冪：`col` より右から始まる、列頭で始まる差商区間（番号 `< L`）の数に 1 を足す。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ddPow (ℓ v q L col : ℕ) : ℕ :=
  1 + ((Finset.range L).filter (fun m' =>
    startRow ℓ (q * ℓ + v) m' = 0 ∧ col < startCol ℓ (q * ℓ + v) m')).card

/- 区間 `m` の冪。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ddPowI (ℓ v q L m : ℕ) : ℕ :=
  1 + ((Finset.range L).filter (fun m' => startRow ℓ (q * ℓ + v) m' = 0 ∧ m < m')).card

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ddPow_in (hv : v < ℓ) (hq : 1 ≤ q) (L m col : ℕ) (h1 : (startCol ℓ (q * ℓ + v) m) ≤ col)
    (h2 : col + 1 ≤ (startCol ℓ (q * ℓ + v) m) + (width ℓ v q (startRow ℓ (q * ℓ + v) m))) : ddPow ℓ v q L col = ddPowI ℓ v q L m := by
  unfold ddPow ddPowI
  congr 2
  refine Finset.filter_congr (fun m' _ => ?_)
  refine and_congr_right (fun ho => ⟨fun hc => ?_, fun hm => ?_⟩)
  · by_contra hm
    have := startCol_le hv hq (show m' ≤ m by omega)
    omega
  · have hn := next_col (q := q) hv m
    rcases Nat.lt_or_ge m' (m + 2) with h' | h'
    · have : m' = m + 1 := by omega
      subst this
      rw [if_pos ho] at hn; omega
    · have := startCol_lt hv hq (show m + 1 < m' by omega)
      split_ifs at hn <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ddPow_prev_aux (hv : v < ℓ) (hq : 1 ≤ q) (L m : ℕ) (hm : 1 ≤ m) :
    ddPow ℓ v q L ((startCol ℓ (q * ℓ + v) m) - 1) =
      1 + ((Finset.range L).filter (fun m' => startRow ℓ (q * ℓ + v) m' = 0 ∧ m ≤ m')).card := by
  unfold ddPow
  have hpos : 1 ≤ (startCol ℓ (q * ℓ + v) m) := by
    have := startCol_lt hv hq (show 0 < m by omega); rw [startCol_zero] at this; omega
  congr 2
  refine Finset.filter_congr (fun m' _ => ?_)
  refine and_congr_right (fun _ => ⟨fun hc => ?_, fun hm' => ?_⟩)
  · by_contra h
    have := startCol_le hv hq (show m' ≤ m - 1 by omega)
    have := startCol_lt hv hq (show m - 1 < m by omega)
    omega
  · have := startCol_le hv hq hm'; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ddPow_prev_ne (hv : v < ℓ) (hq : 1 ≤ q) (L m : ℕ) (hm : 1 ≤ m) (ho : (startRow ℓ (q * ℓ + v) m) ≠ 0) :
    ddPow ℓ v q L ((startCol ℓ (q * ℓ + v) m) - 1) = ddPowI ℓ v q L m := by
  rw [ddPow_prev_aux hv hq L m hm, ddPowI]
  congr 2
  refine Finset.filter_congr (fun m' _ => and_congr_right (fun ho' => ?_))
  constructor
  · intro h; rcases Nat.lt_or_eq_of_le h with h | h
    · exact h
    · subst h; exact absurd ho' ho
  · intro h; exact h.le

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ddPow_prev_eq (hv : v < ℓ) (hq : 1 ≤ q) (L m : ℕ) (hm : 1 ≤ m) (hmL : m < L)
    (ho : (startRow ℓ (q * ℓ + v) m) = 0) : ddPow ℓ v q L ((startCol ℓ (q * ℓ + v) m) - 1) = ddPowI ℓ v q L m + 1 := by
  rw [ddPow_prev_aux hv hq L m hm, ddPowI]
  have hsplit : (Finset.range L).filter (fun m' => startRow ℓ (q * ℓ + v) m' = 0 ∧ m ≤ m') =
      insert m ((Finset.range L).filter (fun m' => startRow ℓ (q * ℓ + v) m' = 0 ∧ m < m')) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hox, hmx⟩
      rcases Nat.lt_or_eq_of_le hmx with h | h
      · exact Or.inr ⟨hx, hox, h⟩
      · exact Or.inl h.symm
    · rintro (h | ⟨hx, hox, h⟩)
      · subst h; exact ⟨hmL, ho, le_rfl⟩
      · exact ⟨hx, hox, h.le⟩
  rw [hsplit, Finset.card_insert_of_notMem (by simp)]
  ring

end

/-! ### 覆われたマスの数 -/

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem card_covered (K ℓ N : ℕ) :
    ((Finset.univ : Finset (Fin K × Fin ℓ)).filter
      (fun x => (x.1 : ℕ) * ℓ + x.2 < N)).card = min (K * ℓ) N := by
  classical
  have e := (finProdFinEquiv : Fin K × Fin ℓ ≃ Fin (K * ℓ))
  have hval : ∀ x : Fin K × Fin ℓ, ((finProdFinEquiv x : Fin (K * ℓ)) : ℕ) = x.1 * ℓ + x.2 := by
    intro x; simp [finProdFinEquiv]; ring
  rw [← Finset.card_map ⟨_, (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding).injective⟩]
  have : ((Finset.univ : Finset (Fin K × Fin ℓ)).filter (fun x => (x.1 : ℕ) * ℓ + x.2 < N)).map
      ⟨_, (finProdFinEquiv.toEmbedding.trans Fin.valEmbedding).injective⟩ =
      Finset.range (min (K * ℓ) N) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Function.Embedding.trans_apply,
      Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hval]
      exact ⟨by rw [← hval]; exact (finProdFinEquiv x).2, hx⟩
    · rintro ⟨h1, h2⟩
      refine ⟨finProdFinEquiv.symm ⟨y, h1⟩, ?_, ?_⟩
      · rw [← hval, Equiv.apply_symm_apply]; exact h2
      · rw [Equiv.apply_symm_apply]
  rw [this, Finset.card_range]

end RectangularH3.DuetU2
end

/- DuetU2.Large85A -/
section
/-!
# 補題8.5（P ≥ 2l）の組み立て、その一：係数の配置と極限

第8.28節の配置を次のように具体化する（論文の連なりの並べ替えは使わず、列番号順に指数を振る）。

* 最後の区間（番号 `L = nI - 1`）を通常区間とし、その理想多項式 `Σ_{r<w₀} T^r e_{sc_L + r}` を
  `P_s` 基底で表した係数を指数 `0, …, w₀-1` に置く（`w₀ = min(w_L, K - sc_L)`）。
* 指数 `w₀` は空けておき（論文の「一回切る」）、差商区間の列 `col` には指数 `w₀ + 1 + col` を使う。
  列の途中の切れ目では前後の区間が同じ列を表すので、同じ指数を共有する。
* 列 `col` の係数には `η^{ddPow col}` を掛ける。`ddPow` は区間内で一定で、列頭で始まる区間の直前で
  1 だけ大きい（`Combin85`）。差商区間の幅は `u` か `u-1`（`u = q`（`v = 0`）、`q+2`（`v > 0`））。

差商区間 `m` の第二因子 `Σ_{i<u} t^{u-1-i} c_{a_m - i}` を `η^{ddPowI m}` で割ると、`η = 0` で
`t^{u-w_m} Σ_{r<w_m} t^r e_{sc_m + r}` と、幅が `u-1` かつ列の途中で始まるときだけ前区間の
末尾の一つ前の列 `e_{sc_m - 1}` が残る（`dPoly_eq`、`dScal_eval_zero`）。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Matrix

/-! ### 一般の補題 -/

/- 第二因子の和の並べ替え。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem reindex_sf {F M : Type*} [Field F] [AddCommGroup M] [Module F M] (x : F) (f : ℕ → M)
    (u w a : ℕ) (hwu : w ≤ u) (huw : u ≤ w + 1) (ha : u ≤ a + 1) :
    ∑ i ∈ range u, x ^ (u - 1 - i) • f (a - i) =
      ∑ r ∈ range w, x ^ (u - w + r) • f (a + 1 - w + r) + (if w < u then f (a - w) else 0) := by
  rcases Nat.lt_or_ge w u with h | h
  · have hu : u = w + 1 := by omega
    subst hu
    rw [sum_range_succ, if_pos h, ← sum_range_reflect (fun i => x ^ (w + 1 - 1 - i) • f (a - i)) w]
    congr 1
    · refine sum_congr rfl (fun r hr => ?_)
      have hr' := mem_range.mp hr
      congr 1 <;> congr 1 <;> omega
    · simp
  · have hu : u = w := le_antisymm h hwu
    subst hu
    rw [if_neg (lt_irrefl _), add_zero, ← sum_range_reflect (fun i => x ^ (u - 1 - i) • f (a - i)) u]
    refine sum_congr rfl (fun r hr => ?_)
    have hr' := mem_range.mp hr
    congr 1 <;> congr 1 <;> omega

/- 単位ベクトル（範囲外の列は零）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ecol {F : Type*} [Field F] {K : ℕ} (c : ℕ) : Fin K → F := fun k => if (k : ℕ) = c then 1 else 0

/- 通常区間の理想多項式の `P_s` 基底での係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ord_coeffs {F : Type*} [Field F] {p : ℕ} (tb : Fin p → F) (K c0 w0 : ℕ) (hw : w0 ≤ p) :
    ∃ cord : ℕ → Fin K → F, ∀ x : F,
      ∑ s ∈ range w0, (Pb (H0 tb) p s).eval x • cord s =
        ∑ r ∈ range w0, x ^ r • (ecol (c0 + r) : Fin K → F) := by
  classical
  have hex : ∀ r, ∃ α : ℕ → F, r < w0 →
      (X ^ r : F[X]) = ∑ b ∈ range w0, α b • Pb (H0 tb) p b := by
    intro r
    by_cases hr : r < w0
    · obtain ⟨α, hα, -⟩ := expand_Pb (H0 tb) p (H0_monic tb) (H0_natDegree tb) w0 hw (X ^ r)
        (Or.inr (by rw [natDegree_X_pow]; exact hr))
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose α hα using hex
  refine ⟨fun s => ∑ r ∈ range w0, α r s • (ecol (c0 + r) : Fin K → F), fun x => ?_⟩
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl (fun r hr => ?_)
  rw [← sum_smul]
  congr 1
  have := congrArg (eval x) (hα r (mem_range.mp hr))
  rw [eval_pow, eval_X, eval_finsetSum] at this
  rw [this]
  refine sum_congr rfl (fun b _ => ?_)
  rw [eval_smul, smul_eq_mul, mul_comm]

/- 消滅形式の第 `c` 列（範囲外は零）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def colOf {F : Type*} [Field F] {K l : ℕ} (Xf : Fin K × Fin l → F) (c : ℕ) : Fin l → F :=
  fun b => if hc : c < K then Xf (⟨c, hc⟩, b) else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dot_tensor {F : Type*} [Field F] {K l : ℕ} (Xf : Fin K × Fin l → F) (y : Fin K → F)
    (z : Fin l → F) :
    Xf ⬝ᵥ (fun x => y x.1 * z x.2) = ∑ k, y k * (z ⬝ᵥ fun b => Xf (k, b)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl (fun k _ => ?_)
  rw [dotProduct, mul_sum]
  exact sum_congr rfl (fun b _ => by ring)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_ecol {F : Type*} [Field F] {K l : ℕ} (Xf : Fin K × Fin l → F) (z : Fin l → F)
    (c : ℕ) : ∑ k : Fin K, (ecol c : Fin K → F) k * (z ⬝ᵥ fun b => Xf (k, b)) =
      z ⬝ᵥ colOf Xf c := by
  classical
  by_cases hc : c < K
  · rw [sum_eq_single ⟨c, hc⟩]
    · simp only [ecol, if_true, one_mul]
      congr 1; funext b; simp [colOf, hc]
    · intro k _ hk
      have : (k : ℕ) ≠ c := fun h => hk (Fin.ext h)
      simp [ecol, this]
    · simp
  · rw [sum_eq_zero (fun k _ => by
      have : (k : ℕ) ≠ c := by omega
      simp [ecol, this])]
    have : colOf Xf c = 0 := by funext b; simp [colOf, hc]
    rw [this, dotProduct_zero]

/-! ### 配置 -/

section Config

variable (l v q K nI : ℕ)

/- 差商区間の最大幅 `u`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def uOf : ℕ := if v = 0 then q else q + 2

/- 通常区間の指数の数 `w₀ = min(w_L, K - sc_L)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def w0Of : ℕ :=
  min (width l v q (startRow l (q * l + v) (nI - 1))) (K - startCol l (q * l + v) (nI - 1))

/- 差商区間 `m` の末尾の指数 `a_m = w₀ + 1 + sc_m + w_m - 1`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def aOf (m : ℕ) : ℕ :=
  w0Of l v q K nI + 1 + startCol l (q * l + v) m + width l v q (startRow l (q * l + v) m) - 1

/- 係数 `c_s`（`η` の多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def cPoly (cord : ℕ → Fin K → ℂ) (s : ℕ) (k : Fin K) : ℂ[X] :=
  if s < w0Of l v q K nI then C (cord s k)
  else if w0Of l v q K nI + 1 ≤ s ∧ (k : ℕ) = s - (w0Of l v q K nI + 1) then
    X ^ ddPow l v q (nI - 1) (s - (w0Of l v q K nI + 1))
  else 0

/- 傾き `x` での第二ベクトル（`η` の多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def yPoly {p : ℕ} (tb : Fin p → ℂ) (cord : ℕ → Fin K → ℂ) (x : ℂ) (k : Fin K) :
    ℂ[X] :=
  ∑ s ∈ range p, (Pb (H0 tb) p s).eval x • cPoly l v q K nI cord s k

/- 差商区間 `m` の第二因子（`η` の多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def dPoly (cord : ℕ → Fin K → ℂ) (x : ℂ) (m : ℕ) (k : Fin K) : ℂ[X] :=
  ∑ i ∈ range (uOf v q), x ^ (uOf v q - 1 - i) • cPoly l v q K nI cord (aOf l v q K nI m - i) k

/- 倍率 `η^{ddPowI m}` を除いた第二因子。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def dScal (x : ℂ) (m : ℕ) (k : Fin K) : ℂ[X] :=
  ∑ r ∈ range (width l v q (startRow l (q * l + v) m)),
      x ^ (uOf v q - width l v q (startRow l (q * l + v) m) + r) •
        (if (k : ℕ) = startCol l (q * l + v) m + r then (1 : ℂ[X]) else 0) +
    (if width l v q (startRow l (q * l + v) m) < uOf v q ∧ 1 ≤ m ∧
        (k : ℕ) = startCol l (q * l + v) m - 1 then
      X ^ (ddPow l v q (nI - 1) (startCol l (q * l + v) m - 1) - ddPowI l v q (nI - 1) m)
    else 0)

end Config

section Facts

variable {l v q K nI : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem width_le_u (hv : v < l) (m : ℕ) :
    width l v q (startRow l (q * l + v) m) ≤ uOf v q ∧
      uOf v q ≤ width l v q (startRow l (q * l + v) m) + 1 := by
  unfold uOf
  split_ifs with hv0
  · subst hv0; rw [width_v0]; omega
  · have h1 := width_pos_v (ℓ := l) (v := v) (q := q) (by omega) (startRow l (q * l + v) m)
    have h2 := width_le (ℓ := l) (v := v) (q := q) (startRow l (q * l + v) m)
    omega

/- 差商区間の第二因子の分解。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dPoly_eq (hv : v < l) (hq : 2 ≤ q) (cord : ℕ → Fin K → ℂ) (x : ℂ) (m : ℕ)
    (hmL : m < nI - 1) (k : Fin K) :
    dPoly l v q K nI cord x m k =
      X ^ ddPowI l v q (nI - 1) m * dScal l v q K nI x m k := by
  classical
  set sc := startCol l (q * l + v) m with hsc
  set w := width l v q (startRow l (q * l + v) m) with hw
  set u := uOf v q with hu
  set w0 := w0Of l v q K nI with hw0
  set L := nI - 1 with hL
  obtain ⟨hwu, huw⟩ := width_le_u (q := q) hv m
  rw [← hw, ← hu] at hwu huw
  have hwq : q ≤ w := width_ge _
  have ha : aOf l v q K nI m = w0 + 1 + sc + w - 1 := rfl
  unfold dPoly
  rw [← hu, reindex_sf x (fun s => cPoly l v q K nI cord s k) u w (aOf l v q K nI m) hwu huw
    (by rw [ha]; omega)]
  unfold dScal
  rw [← hsc, ← hw, ← hu, ← hL, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl (fun r hr => ?_)
    have hr' := mem_range.mp hr
    rw [mul_smul_comm]
    congr 1
    have hidx : aOf l v q K nI m + 1 - w + r = w0 + 1 + (sc + r) := by rw [ha]; omega
    simp only [hidx, cPoly, ← hw0]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    have hpow : ddPow l v q L (sc + r) = ddPowI l v q L m :=
      ddPow_in hv (by omega) L m (sc + r) (by omega) (by omega)
    by_cases hk : (k : ℕ) = sc + r
    · rw [if_pos ⟨by omega, hk⟩, if_pos hk, hpow, mul_one]
    · rw [if_neg (fun h => hk h.2), if_neg hk, mul_zero]
  · have hidx : aOf l v q K nI m - w = w0 + 1 + sc - 1 := by rw [ha]; omega
    by_cases hwu' : w < u
    · rw [if_pos hwu', hidx]
      by_cases hm1 : 1 ≤ m
      · have hsc1 : 1 ≤ sc := by
          have := startCol_lt (ℓ := l) (v := v) (q := q) hv (by omega) (show 0 < m by omega)
          rw [startCol_zero] at this; omega
        have hidx' : w0 + 1 + sc - 1 = w0 + 1 + (sc - 1) := by omega
        rw [hidx']
        unfold cPoly
        rw [← hw0, if_neg (by omega), Nat.add_sub_cancel_left]
        have hge : ddPowI l v q L m ≤ ddPow l v q L (sc - 1) := by
          by_cases hro : startRow l (q * l + v) m = 0
          · rw [ddPow_prev_eq hv (by omega) L m hm1 hmL hro]; omega
          · rw [ddPow_prev_ne hv (by omega) L m hm1 hro]
        by_cases hk : (k : ℕ) = sc - 1
        · rw [if_pos ⟨by omega, hk⟩, if_pos ⟨hwu', hm1, hk⟩, ← pow_add, Nat.add_sub_cancel' hge]
        · rw [if_neg (fun h => hk h.2), if_neg (fun h => hk h.2.2), mul_zero]
      · have hm0 : m = 0 := by omega
        have hsc0 : sc = 0 := by rw [hsc, hm0]; exact startCol_zero
        rw [hsc0, if_neg (fun h => hm1 h.2.1), mul_zero]
        unfold cPoly
        rw [← hw0, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hwu', if_neg (fun h => hwu' h.1), mul_zero]

/- 倍率を除いた第二因子の `η = 0` での値。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dScal_eval_zero (hv : v < l) (hq : 2 ≤ q) (x : ℂ) (m : ℕ) (hmL : m < nI - 1)
    (k : Fin K) :
    (dScal l v q K nI x m k).eval 0 =
      ∑ r ∈ range (width l v q (startRow l (q * l + v) m)),
        x ^ (uOf v q - width l v q (startRow l (q * l + v) m) + r) *
          (ecol (startCol l (q * l + v) m + r) : Fin K → ℂ) k +
      (if width l v q (startRow l (q * l + v) m) < uOf v q ∧ 1 ≤ m ∧
          startRow l (q * l + v) m ≠ 0 then
        (ecol (startCol l (q * l + v) m - 1) : Fin K → ℂ) k else 0) := by
  classical
  unfold dScal
  rw [eval_add, eval_finsetSum]
  congr 1
  · refine sum_congr rfl (fun r _ => ?_)
    rw [eval_smul, smul_eq_mul]
    congr 1
    unfold ecol
    split_ifs <;> simp
  · by_cases h1 : width l v q (startRow l (q * l + v) m) < uOf v q ∧ 1 ≤ m
    · by_cases hro : startRow l (q * l + v) m = 0
      · simp only [hro, ne_eq, not_true_eq_false, and_false, if_false]
        rw [ddPow_prev_eq hv (by omega) (nI - 1) m h1.2 hmL hro]
        split_ifs <;> simp
      · rw [ddPow_prev_ne hv (by omega) (nI - 1) m h1.2 hro, Nat.sub_self, pow_zero]
        by_cases hk : (k : ℕ) = startCol l (q * l + v) m - 1
        · simp [ecol, hk, h1, hro]
        · simp [ecol, hk]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), eval_zero]

/- `c_s` の `η = 0` での値：通常区間の係数だけが残る。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cPoly_eval_zero (cord : ℕ → Fin K → ℂ) (s : ℕ) (k : Fin K) :
    (cPoly l v q K nI cord s k).eval 0 = if s < w0Of l v q K nI then cord s k else 0 := by
  unfold cPoly
  split_ifs with h1 h2
  · simp
  · rw [eval_pow, eval_X, zero_pow]; unfold ddPow; omega
  · simp

end Facts

end RectangularH3.DuetU2
end

/- DuetU2.Lemma85First -/
section
/-!
# 補題8.5 の第一主張（下界）

第24版第8.37節の列族 (69)：`p` 個の基本点と高々一つの追加点（全部で `P` 点）、第二空間 `F^Kd`、
第三空間 `F^l`、傾き `s`、速度 `v`、第二ベクトル `Y`、第三ベクトル `z`、`d` 次元の係数空間
`W ⊆ F^p`（`n = d+1 ≤ p`）について、各位置 `h` で
  `Y_h ⊗ z_h`、`(Σ_{j<p} w_j (v_j - v_h)/(s_j - s_h) Y_j) ⊗ z_h  (w ∈ W)`
を使う（`j = h` の比は自由で `c h` と書く）。

補題8.5 の第一主張は「`P ≤ l` または `K ≤ n` なら一般の階数は `min(P,l) min(K,n)`」。
ここでは、論文の証明どおり `v_j = s_j` とし `W` を成分和零の超平面内に取った具体的な点で、
張る空間の次元が `min(P,l) min(K,n)` 以上であることを示す（`lemma85_first_lower`）。
この下界は `P, l, K, n` の大小によらず成り立ち、上の仮定は等号（上界）にだけ要る。
多項式で径数付けた列行列に対しては `genericRankGE_of_point` で一般の階数の下界になる。
-/

namespace RectangularH3.DuetU2

open Module Submodule

variable {F : Type*} [Field F]

/- 第二因子と第三因子のテンソル積を `Fin Kd → Fin l → F` に実現したもの。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tensor {Kd l : ℕ} (y : Fin Kd → F) (z : Fin l → F) : Fin Kd → Fin l → F :=
  fun a b => y a * z b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tensor_sub {Kd l : ℕ} (y y' : Fin Kd → F) (z : Fin l → F) :
    tensor (y - y') z = tensor y z - tensor y' z := by
  funext a b; simp [tensor, sub_mul]

/- (69) の比 `(v_j - v_h)/(s_j - s_h)`。`j = h` では自由な値 `c h`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ratio {P : ℕ} (s v c : Fin P → F) (h j : Fin P) : F :=
  if j = h then c h else (v j - v h) / (s j - s h)

/- 第8.37節の列族 (69)。追加点（番号 `p` 以上）は係数 `w` を持たない。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def family69 {p P Kd l : ℕ} (hp : p ≤ P) (s v c : Fin P → F) (Y : Fin P → Fin Kd → F)
    (z : Fin P → Fin l → F) (W : Submodule F (Fin p → F)) : Set (Fin Kd → Fin l → F) :=
  {T | ∃ h, T = tensor (Y h) (z h)} ∪
    {T | ∃ h, ∃ w ∈ W, T = tensor (∑ j : Fin p,
      (w j * ratio s v c h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h)}

/- 単位ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def unit {k : ℕ} (i : Fin k) : Fin k → F := Pi.single i 1

/- 証明で使う係数空間 `W = span {e_{i+1} - e_0 : i < d}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def W0 (p d : ℕ) (hdp : d + 1 ≤ p) : Submodule F (Fin p → F) :=
  span F (Set.range fun i : Fin d =>
    (unit (⟨i + 1, by omega⟩ : Fin p) - unit (⟨0, by omega⟩ : Fin p) : Fin p → F))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem W0_linearIndependent (p d : ℕ) (hdp : d + 1 ≤ p) :
    LinearIndependent F (fun i : Fin d =>
      (unit (⟨i + 1, by omega⟩ : Fin p) - unit (⟨0, by omega⟩ : Fin p) : Fin p → F)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrFun hg ⟨i + 1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, unit, smul_eq_mul,
    Pi.zero_apply] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hji
    have h1 : (⟨i + 1, by omega⟩ : Fin p) ≠ ⟨j + 1, by omega⟩ := by
      intro h; apply hji; ext; simp only [Fin.mk.injEq] at h; omega
    have h2 : (⟨i + 1, by omega⟩ : Fin p) ≠ ⟨0, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    simp [h1, h2]
  · intro h; exact absurd (Finset.mem_univ i) h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_W0 (p d : ℕ) (hdp : d + 1 ≤ p) : finrank F (W0 (F := F) p d hdp) = d := by
  rw [W0, finrank_span_eq_card (W0_linearIndependent p d hdp), Fintype.card_fin]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem W0_sum_zero (p d : ℕ) (hdp : d + 1 ≤ p) :
    ∀ w ∈ W0 (F := F) p d hdp, ∑ j, w j = 0 := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp [unit, Finset.sum_sub_distrib]
  | zero => simp
  | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx => simp [← Finset.mul_sum, hx]

/- `v = s`、`c = 1` なら比は常に 1。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ratio_self_one {P : ℕ} (s : Fin P → F) (hs : Function.Injective s) (h j : Fin P) :
    ratio s s (fun _ => 1) h j = 1 := by
  unfold ratio
  split_ifs with hj
  · rfl
  · exact div_self (sub_ne_zero.mpr (fun e => hj (hs e)))

/- 論文の証明の点での列族の性質（`Kd, l` が正の場合）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lemma85_first_lower_pos [CharZero F] {p P Kd l d : ℕ} (hp : p ≤ P) (hdp : d + 1 ≤ p)
    (hK : 0 < Kd) (hl : 0 < l) :
    ∃ (Y : Fin P → Fin Kd → F) (z : Fin P → Fin l → F),
      min P l * min Kd (d + 1) ≤ finrank F (span F (family69 hp (fun h => (h : F))
        (fun h => (h : F)) (fun _ => 1) Y z (W0 p d hdp))) := by
  classical
  set m := min Kd (d + 1) with hm
  set q := min P l with hq
  have hmK : m ≤ Kd := min_le_left _ _
  have hmd : m ≤ d + 1 := min_le_right _ _
  have hm0 : 0 < m := lt_min hK (Nat.succ_pos d)
  let Y : Fin P → Fin Kd → F := fun h =>
    if hh : (h : ℕ) < m then unit (⟨h, by omega⟩ : Fin Kd) else unit (⟨0, hK⟩ : Fin Kd)
  let z : Fin P → Fin l → F := fun h =>
    if hh : (h : ℕ) < l then unit (⟨h, hh⟩ : Fin l) else unit (⟨0, hl⟩ : Fin l)
  refine ⟨Y, z, ?_⟩
  set s : Fin P → F := fun h => (h : F) with hsdef
  have hs : Function.Injective s := by
    intro a b hab
    simp only [hsdef] at hab
    exact Fin.ext (by exact_mod_cast hab)
  set S := span F (family69 hp s s (fun _ => 1) Y z (W0 p d hdp)) with hSdef
  -- (L1) 各位置の通常列
  have L1 : ∀ h, tensor (Y h) (z h) ∈ S := fun h =>
    subset_span (Or.inl ⟨h, rfl⟩)
  -- (L2) 係数 e_{i+1} - e_0 による列
  have L2 : ∀ (i : Fin d) (h : Fin P),
      tensor (Y ⟨i + 1, by omega⟩ - Y ⟨0, by omega⟩) (z h) ∈ S := by
    intro i h
    refine subset_span (Or.inr ⟨h, _, subset_span ⟨i, rfl⟩, ?_⟩)
    congr 1
    simp only [ratio_self_one s hs, mul_one, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
      unit]
    rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin p),
      Finset.sum_eq_single (⟨0, by omega⟩ : Fin p)]
    · simp [Fin.castLE]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro j _ hj; simp [Ne.symm hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have Y0 : Y ⟨0, by omega⟩ = unit (⟨0, hK⟩ : Fin Kd) := by
    simp [Y, hm0]
  -- (L3) 第二因子 e_0
  have L3 : ∀ h, tensor (unit (⟨0, hK⟩ : Fin Kd)) (z h) ∈ S := by
    intro h
    by_cases hh : (h : ℕ) < m
    · by_cases h0 : (h : ℕ) = 0
      · have : Y h = unit (⟨0, hK⟩ : Fin Kd) := by
          simp only [Y, dif_pos hh]; congr 1; ext; exact h0
        rw [← this]; exact L1 h
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, (h : ℕ) = i + 1 := ⟨(h : ℕ) - 1, by omega⟩
        have hid : i < d := by omega
        have hY : Y ⟨i + 1, by omega⟩ = Y h := by congr 1; ext; exact hi.symm
        have := sub_mem (L1 h) (L2 ⟨i, hid⟩ h)
        rwa [← tensor_sub, hY, Y0, sub_sub_cancel] at this
    · have : Y h = unit (⟨0, hK⟩ : Fin Kd) := by simp only [Y, dif_neg hh]
      rw [← this]; exact L1 h
  -- (L4) 第二因子 e_a（a < m）
  have L4 : ∀ (a : ℕ) (ha : a < m) (h : Fin P),
      tensor (unit (⟨a, by omega⟩ : Fin Kd)) (z h) ∈ S := by
    intro a ha h
    by_cases h0 : a = 0
    · subst h0; exact L3 h
    · obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
      have hid : i < d := by omega
      have hY : Y ⟨i + 1, by omega⟩ = unit (⟨i + 1, by omega⟩ : Fin Kd) := by
        simp only [Y, dif_pos ha]
      have := add_mem (L2 ⟨i, hid⟩ h) (L3 h)
      rwa [tensor_sub, hY, Y0, sub_add_cancel] at this
  -- 一次独立な族
  let b : Fin m × Fin q → (Fin Kd → Fin l → F) := fun x =>
    tensor (unit (⟨x.1, by omega⟩ : Fin Kd)) (unit (⟨x.2, by omega⟩ : Fin l))
  have hbS : ∀ x, b x ∈ S := by
    intro x
    have hxP : (x.2 : ℕ) < P := lt_of_lt_of_le x.2.2 (min_le_left _ _)
    have hxl : (x.2 : ℕ) < l := lt_of_lt_of_le x.2.2 (min_le_right _ _)
    have hz : z ⟨x.2, hxP⟩ = unit (⟨x.2, hxl⟩ : Fin l) := by simp only [z, dif_pos hxl]
    have := L4 x.1 x.1.2 ⟨x.2, hxP⟩
    rwa [hz] at this
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have := congrFun (congrFun hg ⟨x.1, by omega⟩) ⟨x.2, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b, tensor,
      unit] at this
    rw [Finset.sum_eq_single x] at this
    · simpa using this
    · intro y _ hyx
      have : ((y.1 : ℕ) ≠ x.1) ∨ ((y.2 : ℕ) ≠ x.2) := by
        by_contra! hc; exact hyx (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
      rcases this with h1 | h2
      · have : (⟨x.1, by omega⟩ : Fin Kd) ≠ ⟨y.1, by omega⟩ := by
          intro e; apply h1; simp only [Fin.mk.injEq] at e; omega
        simp [Pi.single_apply, this]
      · have : (⟨x.2, by omega⟩ : Fin l) ≠ ⟨y.2, by omega⟩ := by
          intro e; apply h2; simp only [Fin.mk.injEq] at e; omega
        simp [Pi.single_apply, this]
    · intro h0; exact absurd (Finset.mem_univ x) h0
  have hle : span F (Set.range b) ≤ S := span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hbS x)
  have := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  rw [mul_comm]; exact this

/- **補題8.5 第一主張の下界。** `d+1 ≤ p ≤ P` のとき、相異なる傾き・速度、`d` 次元で
成分和零の `W` を選べて、(69) の張る空間の次元は `min(P,l)·min(K,n)` 以上（`n = d+1`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lemma85_first_lower [CharZero F] {p P Kd l d : ℕ} (hp : p ≤ P) (hdp : d + 1 ≤ p) :
    ∃ (s v c : Fin P → F) (Y : Fin P → Fin Kd → F) (z : Fin P → Fin l → F)
      (W : Submodule F (Fin p → F)),
      Function.Injective s ∧ Function.Injective v ∧ finrank F W = d ∧
      (∀ w ∈ W, ∑ j, w j = 0) ∧
      min P l * min Kd (d + 1) ≤ finrank F (span F (family69 hp s v c Y z W)) := by
  have hs : Function.Injective (fun h : Fin P => (h : F)) := by
    intro a b hab
    simp only at hab
    exact Fin.ext (by exact_mod_cast hab)
  by_cases hK : 0 < Kd
  · by_cases hl : 0 < l
    · obtain ⟨Y, z, hYz⟩ := lemma85_first_lower_pos (F := F) hp hdp hK hl
      exact ⟨_, _, _, Y, z, _, hs, hs, finrank_W0 p d hdp, W0_sum_zero p d hdp, hYz⟩
    · refine ⟨_, _, fun _ => 1, fun _ _ => 0, fun _ _ => 0, _, hs, hs, finrank_W0 p d hdp,
        W0_sum_zero p d hdp, ?_⟩
      simp [Nat.eq_zero_of_not_pos hl]
  · refine ⟨_, _, fun _ => 1, fun _ _ => 0, fun _ _ => 0, _, hs, hs, finrank_W0 p d hdp,
      W0_sum_zero p d hdp, ?_⟩
    simp [Nat.eq_zero_of_not_pos hK]

end RectangularH3.DuetU2
end

/- DuetU2.Large85B -/
section
/-!
# 補題8.5（P ≥ 2l）の組み立て、その二：全体の階数

`J(T)` の根 `t_h`（`P = qℓ + v` 個、全て非零で相異なる）と左核 `ζ_h` を与えると、`Large85A` の配置で
(69) の列族の張る空間の次元は `min(Kℓ, nI·P)` 以上になる（`large_core`）。

証明：`η` の多項式としての列族 `V`（通常列と各差商区間の列）と、差商区間の列を `η^{ddPowI m}`
で割った族 `V'` を作る。`η = 0` での `V'` を消す形式は、通常区間では理想の検査を、差商区間では
理想の検査に前区間の末尾の一つ前の列の一項を加えたものを満たす。繰り越し版の区間定理により、
覆われたマス以外で零の形式は零。消滅形式の原理で `η = 0` の次元は `min(Kℓ, nI·P)` 以上、
極限の原理で有限個を除く `η` でも同じ。その `η` の列は全て (69) の族に入る（第二因子の恒等式）。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Matrix Module Submodule

/- 区間の理想的な検査の値。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dot_Fpoly {ℓ : ℕ} (Xs : ℕ → Fin ℓ → ℂ) (ζ : Fin ℓ → ℂ) (c w : ℕ) (x : ℂ) :
    ζ ⬝ᵥ (fun b => (Fpoly Xs c w b).eval x) = ∑ r ∈ range w, x ^ r * (ζ ⬝ᵥ Xs (c + r)) := by
  simp only [Fpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun r _ => sum_congr rfl (fun b _ => by ring))

/- (69) の比は差商。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ratio_eq_divDiff {P : ℕ} (t : Fin P → ℂ) (ht : Function.Injective t) (u : ℕ) (h j : Fin P) :
    ratio t (fun h => t h ^ u) (fun h => (u : ℂ) * t h ^ (u - 1)) h j = divDiff u (t j) (t h) := by
  unfold ratio divDiff
  by_cases hj : j = h
  · subst hj; simp
  · rw [if_neg hj, if_neg (fun e => hj (ht e))]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_range_ite_lt {M : Type*} [AddCommMonoid M] (f : ℕ → M) {w p : ℕ} (h : w ≤ p) :
    ∑ s ∈ range p, (if s < w then f s else 0) = ∑ s ∈ range w, f s := by
  rw [← sum_range_add_sum_Ico _ h, sum_eq_zero (s := Ico w p) (fun s hs => if_neg (by
    simp only [mem_Ico] at hs; omega)), add_zero]
  exact sum_congr rfl (fun s hs => if_pos (mem_range.mp hs))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_ecol_lin {K l : ℕ} (Xf : Fin K × Fin l → ℂ) (z : Fin l → ℂ) (n : ℕ) (a : ℕ → ℂ)
    (c : ℕ → ℕ) :
    ∑ k : Fin K, (∑ r ∈ range n, a r * (ecol (c r) : Fin K → ℂ) k) * (z ⬝ᵥ fun b => Xf (k, b)) =
      ∑ r ∈ range n, a r * (z ⬝ᵥ colOf Xf (c r)) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun r _ => ?_)
  rw [← sum_ecol Xf z (c r), mul_sum]
  exact sum_congr rfl (fun k _ => by ring)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem large_core {l v q p K nI d : ℕ} (hv : v < l) (hq : 2 ≤ q) (hp : p ≤ q * l + v)
    (hnI : 1 ≤ nI) (hnIK : (nI - 1) * (q * l + v) < K * l)
    (hbud : min K ((nI * (q * l + v) + l - 1) / l) + 2 ≤ p) (hd : nI - 1 ≤ d) (hdp : d ≤ p)
    (β : Fin l → ℂ) (hβ : ∀ j, β j ≠ 0) (t : Fin (q * l + v) → ℂ) (ht : Function.Injective t)
    (ht0 : ∀ h, t h ≠ 0) (c0 : ℂ) (hc0 : c0 ≠ 0)
    (hdet : (Jmat l v q hv β).det = C c0 * ∏ h, (Polynomial.X - C (t h)))
    (ζ : Fin (q * l + v) → Fin l → ℂ)
    (hζ : ∀ h, ζ h ᵥ* ((Jmat l v q hv β).map (eval (t h))) = 0)
    (hker : ∀ h (x : Fin l → ℂ), x ᵥ* ((Jmat l v q hv β).map (eval (t h))) = 0 →
      ∃ a : ℂ, x = a • ζ h) :
    ∃ (s vv cc : Fin (q * l + v) → ℂ) (Y : Fin (q * l + v) → Fin K → ℂ)
      (z : Fin (q * l + v) → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (K * l) (nI * (q * l + v)) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  classical
  set L := nI - 1 with hLdef
  have hl : 0 < l := by omega
  set tb : Fin p → ℂ := fun j => t (Fin.castLE hp j) with htbdef
  have htb : Function.Injective tb := fun a b hab => Fin.castLE_injective hp (ht hab)
  set w0 := w0Of l v q K nI with hw0def
  set u := uOf v q with hudef
  -- 予算
  have hscL : startCol l (q * l + v) L < K := by
    unfold startCol; rw [Nat.div_lt_iff_lt_mul hl]; exact hnIK
  have hceil : startCol l (q * l + v) L + width l v q (startRow l (q * l + v) L) = (nI * (q * l + v) + l - 1) / l := by
    rw [ceil_eq hv L, show L + 1 = nI by omega]
  have hw0sc : w0 + startCol l (q * l + v) L + 2 ≤ p := by
    have : w0 + startCol l (q * l + v) L = min K ((nI * (q * l + v) + l - 1) / l) := by
      rw [hw0def, w0Of, ← hLdef, ← hceil]; omega
    omega
  have hw0p : w0 ≤ p := by omega
  have hscle : ∀ m, m < L → startCol l (q * l + v) m + width l v q (startRow l (q * l + v) m) ≤ startCol l (q * l + v) L + 1 := by
    intro m hm
    have h1 := next_col (q := q) hv m
    have h2 := startCol_le (ℓ := l) (v := v) (q := q) hv (by omega) (show m + 1 ≤ L by omega)
    split_ifs at h1 <;> omega
  have haP : ∀ m, m < L → aOf l v q K nI m < p := by
    intro m hm
    have := hscle m hm
    have hw := width_ge (ℓ := l) (v := v) (q := q) (startRow l (q * l + v) m)
    unfold aOf; rw [← hw0def]; omega
  have hau : ∀ m, u ≤ aOf l v q K nI m + 1 := by
    intro m
    have := (width_le_u (q := q) hv m).2
    have hw := width_ge (ℓ := l) (v := v) (q := q) (startRow l (q * l + v) m)
    unfold aOf; rw [← hw0def]; omega
  -- 通常区間の係数
  obtain ⟨cord, hcord⟩ := ord_coeffs tb K (startCol l (q * l + v) L) w0 hw0p
  -- 係数抽出の指数の集合
  obtain ⟨A, hA1, hA2, hAcard⟩ := exists_subsuperset_card_eq (n := d)
    (show (range L).image (aOf l v q K nI) ⊆ range p by
      intro a ha
      obtain ⟨m, hm, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (haP m (mem_range.mp hm)))
    (card_image_le.trans (by rw [card_range]; exact hd)) (by rw [card_range]; exact hdp)
  set W : Submodule ℂ (Fin p → ℂ) := span ℂ (Set.range fun a : A => wForm tb (a : ℕ)) with hWdef
  have hWli : LinearIndependent ℂ (fun a : A => wForm tb (a : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a0
    have ha0 : (a0 : ℕ) < p := mem_range.mp (hA2 a0.2)
    have key : ∀ a : A, ∑ h, wForm tb (a : ℕ) h * (tb h ^ 0 * (Pb (H0 tb) p a0).eval (tb h)) =
        if (a0 : ℕ) + 0 = a then 1 else 0 := fun a =>
      wForm_identity tb htb a0 0 a ha0 (Nat.zero_le _) (mem_range.mp (hA2 a.2))
    have hsum : ∑ a : A, g a * (∑ h, wForm tb (a : ℕ) h *
        (tb h ^ 0 * (Pb (H0 tb) p a0).eval (tb h))) = 0 := by
      have : ∀ h, ∑ a : A, g a * wForm tb (a : ℕ) h = 0 := fun h => by
        have := congrFun hg h
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero (fun h _ => ?_)
      rw [← zero_mul (tb h ^ 0 * eval (tb h) (Pb (H0 tb) p ↑a0)), ← this h, sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)
    have hsel : ∑ a : A, g a * (if (a0 : ℕ) + 0 = a then (1 : ℂ) else 0) = g a0 := by
      rw [Fintype.sum_eq_single a0]
      · simp
      · intro a ha
        rw [if_neg (fun h => ha (Subtype.ext (by simpa using h.symm))), mul_zero]
    simp only [key] at hsum
    rw [hsel] at hsum
    exact hsum
  have hWrank : finrank ℂ W = d := by
    rw [hWdef, finrank_span_eq_card hWli, Fintype.card_coe, hAcard]
  have hWmem : ∀ m, m < L → wForm tb (aOf l v q K nI m) ∈ W := by
    intro m hm
    exact subset_span ⟨⟨_, hA1 (mem_image_of_mem _ (mem_range.mpr hm))⟩, rfl⟩
  -- 列族（η の多項式）
  let V : Fin (q * l + v) ⊕ (Fin L × Fin (q * l + v)) → Fin K × Fin l → ℂ[X] :=
    Sum.elim (fun h x => yPoly l v q K nI tb cord (t h) x.1 * C (ζ h x.2))
      (fun mh x => dPoly l v q K nI cord (t mh.2) mh.1 x.1 * C (ζ mh.2 x.2))
  let V' : Fin (q * l + v) ⊕ (Fin L × Fin (q * l + v)) → Fin K × Fin l → ℂ[X] :=
    Sum.elim (fun h x => yPoly l v q K nI tb cord (t h) x.1 * C (ζ h x.2))
      (fun mh x => dScal l v q K nI (t mh.2) mh.1 x.1 * C (ζ mh.2 x.2))
  let e : Fin (q * l + v) ⊕ (Fin L × Fin (q * l + v)) → ℕ :=
    Sum.elim (fun _ => 0) (fun mh => ddPowI l v q L mh.1)
  have hV : ∀ k x, V k x = X ^ e k * V' k x := by
    intro k x
    rcases k with h | ⟨m, h⟩
    · simp [V, V', e]
    · simp only [V, V', e, Sum.elim_inr]
      rw [dPoly_eq hv hq cord (t h) m (by have := m.2; omega) x.1]; ring
  -- η = 0 での消滅形式
  set C0 : Finset (Fin K × Fin l) :=
    univ.filter (fun x => (x.1 : ℕ) * l + x.2 < nI * (q * l + v)) with hC0
  have hann : C0.card ≤ finrank ℂ (span ℂ (Set.range fun k => fun x => (V' k x).eval 0)) := by
    refine le_finrank_span_of_annihilator _ C0 (fun Xf hout hvan => ?_)
    have hvanK : ∀ k, Xf ⬝ᵥ (fun x => (V' k x).eval 0) = 0 := fun k => hvan _ ⟨k, rfl⟩
    -- 通常列
    have hord : ∀ h, ∑ r ∈ range w0,
        t h ^ r * (ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) L + r)) = 0 := by
      intro h
      have hv0 := hvanK (Sum.inl h)
      have hy : ∀ k, (yPoly l v q K nI tb cord (t h) k).eval 0 =
          ∑ r ∈ range w0, t h ^ r * (ecol (startCol l (q * l + v) L + r) : Fin K → ℂ) k := by
        intro k
        have := congrFun (hcord (t h)) k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [← this, yPoly, eval_finsetSum]
        simp only [eval_smul, cPoly_eval_zero, smul_eq_mul, mul_ite, mul_zero]
        rw [← hw0def]
        exact sum_range_ite_lt _ hw0p
      have : (fun x : Fin K × Fin l => (V' (Sum.inl h) x).eval 0) =
          fun x => (yPoly l v q K nI tb cord (t h) x.1).eval 0 * ζ h x.2 := by
        funext x; simp [V']
      rw [this, dot_tensor Xf (fun k => (yPoly l v q K nI tb cord (t h) k).eval 0) (ζ h)] at hv0
      simp only [hy] at hv0
      rwa [sum_ecol_lin] at hv0
    -- 差商区間の列
    have hdd : ∀ m (hm : m < L) h,
        ∑ r ∈ range (width l v q (startRow l (q * l + v) m)),
          t h ^ (u - width l v q (startRow l (q * l + v) m) + r) *
            (ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) m + r)) +
        (if width l v q (startRow l (q * l + v) m) < u ∧ 1 ≤ m ∧
            startRow l (q * l + v) m ≠ 0 then
          ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) m - 1) else 0) = 0 := by
      intro m hm h
      have hv0 := hvanK (Sum.inr (⟨m, hm⟩, h))
      have : (fun x : Fin K × Fin l => (V' (Sum.inr (⟨m, hm⟩, h)) x).eval 0) =
          fun x => (dScal l v q K nI (t h) m x.1).eval 0 * ζ h x.2 := by
        funext x; simp [V']
      rw [this, dot_tensor Xf (fun k => (dScal l v q K nI (t h) m k).eval 0) (ζ h)] at hv0
      simp only [dScal_eval_zero hv hq (t h) m (by omega : m < nI - 1), add_mul] at hv0
      rw [sum_add_distrib, sum_ecol_lin] at hv0
      rw [← hudef] at hv0
      convert hv0 using 2
      split_ifs
      · exact (sum_ecol Xf (ζ h) _).symm
      · simp
    have hXs := strip_zero_carry_of_eval hv hq β hβ t ht c0 hc0 hdet ζ hζ hker (colOf Xf) nI
      (fun m hm hpen h => ?_) (fun c i hci => ?_)
    · funext x
      have := congrFun (hXs x.1) x.2
      simpa [colOf, x.1.2] using this
    · rw [dot_Fpoly]
      by_cases hmL : m < L
      · have h1 := hdd m hmL h
        have hext : (if width l v q (startRow l (q * l + v) m) < u ∧ 1 ≤ m ∧
            startRow l (q * l + v) m ≠ 0 then
            ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) m - 1) else 0) = 0 := by
          split_ifs with hc
          · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            have hn := next_col (q := q) hv m'
            rw [if_neg hc.2.2] at hn
            have hpc : penultCol l v q m' = startCol l (q * l + v) (m' + 1) - 1 := by
              unfold penultCol; omega
            rw [← hpc, hpen m' (by omega), dotProduct_zero]
          · rfl
        rw [hext, add_zero] at h1
        have h2 : t h ^ (u - width l v q (startRow l (q * l + v) m)) *
            ∑ r ∈ range (width l v q (startRow l (q * l + v) m)),
              t h ^ r * (ζ h ⬝ᵥ colOf Xf (startCol l (q * l + v) m + r)) = 0 := by
          rw [mul_sum, ← h1]
          exact sum_congr rfl (fun r _ => by rw [pow_add]; ring)
        exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (ht0 h))
      · have hmeq : m = L := by omega
        subst hmeq
        have hw0le : w0 ≤ width l v q (startRow l (q * l + v) L) := by
          rw [hw0def, w0Of, ← hLdef]; exact min_le_left _ _
        rw [← sum_range_add_sum_Ico _ hw0le, hord h, zero_add]
        refine sum_eq_zero (fun r hr => ?_)
        simp only [mem_Ico] at hr
        have hK : K ≤ startCol l (q * l + v) L + r := by
          have : w0 = min (width l v q (startRow l (q * l + v) L)) (K - startCol l (q * l + v) L) := by
            rw [hw0def, w0Of, ← hLdef]
          omega
        have : colOf Xf (startCol l (q * l + v) L + r) = 0 := by
          funext b; simp [colOf, show ¬ (startCol l (q * l + v) L + r < K) by omega]
        rw [this, dotProduct_zero, mul_zero]
    · unfold colOf
      split_ifs with hc
      · exact hout _ (by simp [hC0]; omega)
      · rfl
  have hcard : C0.card = min (K * l) (nI * (q * l + v)) := card_covered K l _
  obtain ⟨ε, -, -, hε⟩ := exists_finrank_span_ge_of_limit V V' e hV ∅
  -- η = ε での列は (69) の族に入る
  set cε : ℕ → Fin K → ℂ := fun s k => (cPoly l v q K nI cord s k).eval ε with hcε
  refine ⟨t, fun h => t h ^ u, fun h => (u : ℂ) * t h ^ (u - 1), fun h => Yat tb cε (t h), ζ, W,
    ht, hWrank, ?_⟩
  set fam := family69 hp t (fun h => t h ^ u) (fun h => (u : ℂ) * t h ^ (u - 1))
    (fun h => Yat tb cε (t h)) ζ W with hfam
  let fl : (Fin K → Fin l → ℂ) →ₗ[ℂ] (Fin K × Fin l → ℂ) :=
    (LinearEquiv.curry ℂ ℂ (Fin K) (Fin l)).symm.toLinearMap
  have hsub : Set.range (fun k => fun x => (V k x).eval ε) ⊆ fl '' fam := by
    rintro _ ⟨k, rfl⟩
    rcases k with h | ⟨⟨m, hm⟩, h⟩
    · refine ⟨tensor (Yat tb cε (t h)) (ζ h), Or.inl ⟨h, rfl⟩, ?_⟩
      funext x
      show Yat tb cε (t h) x.1 * ζ h x.2 = _
      simp only [V, Sum.elim_inl, eval_mul, eval_C]
      congr 1
      simp [yPoly, Yat, eval_finsetSum, Finset.sum_apply, hcε]
    · refine ⟨tensor (∑ j : Fin p, (wForm tb (aOf l v q K nI m) j *
          ratio t (fun h => t h ^ u) (fun h => (u : ℂ) * t h ^ (u - 1)) h (Fin.castLE hp j)) •
          Yat tb cε (t (Fin.castLE hp j))) (ζ h), Or.inr ⟨h, _, hWmem m hm, rfl⟩, ?_⟩
      funext x
      show (∑ j : Fin p, (wForm tb (aOf l v q K nI m) j *
          ratio t (fun h => t h ^ u) (fun h => (u : ℂ) * t h ^ (u - 1)) h (Fin.castLE hp j)) •
          Yat tb cε (t (Fin.castLE hp j))) x.1 * ζ h x.2 = _
      simp only [V, Sum.elim_inr, eval_mul, eval_C]
      congr 1
      have hsf := second_factor tb htb cε u (aOf l v q K nI m) (hau m) (haP m hm) (t h)
      simp only [ratio_eq_divDiff t ht u, mul_smul] 
      have hY : ∀ j : Fin p, Yat tb cε (t (Fin.castLE hp j)) = Yvec tb cε j := fun j => rfl
      simp only [hY]
      have hsf' : (∑ j : Fin p, wForm tb (aOf l v q K nI m) j •
          divDiff u (t (Fin.castLE hp j)) (t h) • Yvec tb cε j) = _ := hsf
      rw [hsf']
      simp [dPoly, eval_finsetSum, Finset.sum_apply, hcε, ← hudef]
  calc min (K * l) (nI * (q * l + v)) = C0.card := hcard.symm
    _ ≤ _ := hann
    _ ≤ _ := hε
    _ ≤ finrank ℂ (span ℂ (fl '' fam)) := Submodule.finrank_mono (span_mono hsub)
    _ = finrank ℂ (span ℂ fam) := by
      rw [Submodule.span_image]
      exact LinearEquiv.finrank_map_eq (LinearEquiv.curry ℂ ℂ (Fin K) (Fin l)).symm _

end RectangularH3.DuetU2
end

/- DuetU2.SmallA -/
section
/-!
# 第8.40節：傾きを三乗根に近づける族（P < 2l）

* 傾き `s_h(ε) = τ_h - ε/(3λ_h) + ε² h`（`τ_h = θ_h²`、`θ_h³ = 1`）。`s_h³ - 1 = ε Q_h`、`Q_h(0) = -τ_h²/λ_h`。
* 係数 `c_a`：指数 `a = o + 2 + q`（`q ≤ K - o`）に `ε^{E(q)} e_q`、`E(q) = d + 1 - #{番号付き ≤ q}`。
* 番号付きの位置 `q` の差商列の第二因子 (71) `F = (s³-1)c_a + s²c_{a-1} + s c_{a-2} + c_{a-3}` は
  `ε^{E(q-1)} F'` と割れ（`FP_eq`）、`F'(0)` は `-τ²/λ e_q + τ² e_{q-1} + [q-1 は番号なし] τ e_{q-2}`（`FPp_eval0`）。
* 通常列 `Y_h = Σ_ν c_ν P_ν(s_h)` を `ε` の多項式として書く（基本点の積 `H_0` も `ε` の多項式）。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial

variable {P : ℕ}

/- 傾きの多項式。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def sP (θ lam : Fin P → ℂ) (h : Fin P) : ℂ[X] :=
  C (θ h ^ 2) - X * C ((3 * lam h)⁻¹) + X ^ 2 * C ((h : ℕ) : ℂ)

/- `s = τ + ε r`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def rP (lam : Fin P → ℂ) (h : Fin P) : ℂ[X] :=
  -C ((3 * lam h)⁻¹) + X * C ((h : ℕ) : ℂ)

/- `s³ - 1 = ε Q`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def QP (θ lam : Fin P → ℂ) (h : Fin P) : ℂ[X] :=
  3 * C (θ h ^ 4) * rP lam h + 3 * C (θ h ^ 2) * X * rP lam h ^ 2 + X ^ 2 * rP lam h ^ 3

variable {θ lam : Fin P → ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sP_eq (h : Fin P) : sP θ lam h = C (θ h ^ 2) + X * rP lam h := by
  simp only [sP, rP]; ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sP_cube (hθ : ∀ h, θ h ^ 3 = 1) (h : Fin P) :
    sP θ lam h ^ 3 - 1 = X * QP θ lam h := by
  have h6 : C (θ h ^ 2) ^ 3 = 1 := by
    rw [← C_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hθ h, one_pow, C_1]
  rw [sP_eq, QP]
  have e4 : C (θ h ^ 4) = C (θ h ^ 2) ^ 2 := by rw [← C_pow, ← pow_mul]
  rw [e4]
  linear_combination h6

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sP_eval0 (h : Fin P) : (sP θ lam h).eval 0 = θ h ^ 2 := by simp [sP]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem QP_eval0 (hlam : ∀ h, lam h ≠ 0) (h : Fin P) :
    (QP θ lam h).eval 0 = -(θ h ^ 4) / lam h := by
  simp only [QP, rP, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_neg, eval_ofNat]
  field_simp [hlam h]
  ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sP_injective (h h' : Fin P) (hne : h ≠ h') : sP θ lam h ≠ sP θ lam h' := by
  intro he
  have := congrArg (fun f => f.coeff 2) he
  simp only [sP, coeff_add, coeff_sub, coeff_C, coeff_X_mul, coeff_X_pow_mul'] at this
  simp at this
  exact hne (Fin.ext (by exact_mod_cast this))

/-! ### 係数と第二因子 -/

variable (b : ℕ → ℕ) (S o : ℕ)

/- 指数を持つ最後の位置 `K - o`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Qm : ℕ := startP b S + b S + 2 - o

/- ε の冪 `E(q) = d + 1 - cnt(q)`、`d = cnt(K - o)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Ee (q : ℕ) : ℕ := cntP b S (Qm b S o) + 1 - cntP b S q

/- 指数 `a` の係数ベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def cP {K : ℕ} (a : ℕ) : Fin K → ℂ[X] :=
  fun r => if o + 2 ≤ a ∧ a - (o + 2) ≤ Qm b S o ∧ (r : ℕ) = a - (o + 2) then
    X ^ Ee b S o (a - (o + 2)) else 0

/- 第二因子 (71)。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def FP {K : ℕ} (q : ℕ) (h : Fin P) : Fin K → ℂ[X] :=
  fun r => (sP θ lam h ^ 3 - 1) * cP b S o (o + 2 + q) r + sP θ lam h ^ 2 * cP b S o (o + 2 + q - 1) r +
    sP θ lam h * cP b S o (o + 2 + q - 2) r + cP b S o (o + 2 + q - 3) r

/- `ε^{E(q-1)}` で割った第二因子。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def FPp {K : ℕ} (q : ℕ) (h : Fin P) : Fin K → ℂ[X] :=
  fun r => (if (r : ℕ) = q then QP θ lam h else 0) + (if (r : ℕ) + 1 = q then sP θ lam h ^ 2 else 0) +
    (if (r : ℕ) + 2 = q then sP θ lam h * X ^ (Ee b S o (q - 2) - Ee b S o (q - 1)) else 0) +
    (if (r : ℕ) + 3 = q then X ^ (Ee b S o (q - 3) - Ee b S o (q - 1)) else 0)

variable {b S o}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cP_eq {K : ℕ} {q : ℕ} (hq : q ≤ Qm b S o) (r : Fin K) :
    cP (K := K) b S o (o + 2 + q) r = if (r : ℕ) = q then X ^ Ee b S o q else 0 := by
  simp only [cP, show o + 2 ≤ o + 2 + q by omega, show o + 2 + q - (o + 2) = q by omega, hq, true_and]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cP_low {K : ℕ} {a : ℕ} (ha : a < o + 2) (r : Fin K) : cP (K := K) b S o a r = 0 := by
  simp only [cP]; rw [if_neg (by omega)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Ee_ge_one {q : ℕ} (hq : q ≤ Qm b S o) : 1 ≤ Ee b S o q := by
  have := cntP_mono (b := b) (S := S) hq
  unfold Ee; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Ee_mono {q q' : ℕ} (h : q ≤ q') : Ee b S o q' ≤ Ee b S o q := by
  have := cntP_mono (b := b) (S := S) h
  unfold Ee; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Ee_num {q : ℕ} (hq : isNum b S q) (hqQ : q ≤ Qm b S o) (hq1 : 1 ≤ q) :
    Ee b S o q + 1 = Ee b S o (q - 1) := by
  have hs := cntP_succ (b := b) (S := S) (q - 1)
  rw [show q - 1 + 1 = q by omega, if_pos hq] at hs
  have := cntP_mono (b := b) (S := S) hqQ
  unfold Ee; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem num_pos {q : ℕ} (hq : isNum b S q) : 1 ≤ q := by
  obtain ⟨i, -, h1, -⟩ := hq; omega

/- **第二因子の割り算。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem FP_eq {K : ℕ} {q : ℕ} (hq : isNum b S q) (hqQ : q ≤ Qm b S o) (hθ : ∀ h, θ h ^ 3 = 1)
    (h : Fin P) (r : Fin K) :
    FP (θ := θ) (lam := lam) b S o q h r = X ^ Ee b S o (q - 1) * FPp (θ := θ) (lam := lam) b S o q h r := by
  have hq1 := num_pos hq
  have hE := Ee_num hq hqQ hq1
  have e1 : o + 2 + q - 1 = o + 2 + (q - 1) := by omega
  simp only [FP, FPp]
  rw [cP_eq hqQ, e1, cP_eq (by omega), sP_cube hθ]
  by_cases hq2 : 2 ≤ q
  · rw [show o + 2 + q - 2 = o + 2 + (q - 2) by omega, cP_eq (by omega)]
    by_cases hq3 : 3 ≤ q
    · rw [show o + 2 + q - 3 = o + 2 + (q - 3) by omega, cP_eq (by omega)]
      have m2 := Ee_mono (b := b) (S := S) (o := o) (show q - 2 ≤ q - 1 by omega)
      have m3 := Ee_mono (b := b) (S := S) (o := o) (show q - 3 ≤ q - 1 by omega)
      by_cases r0 : (r : ℕ) = q
      · simp only [r0, if_true, show ¬ q + 1 = q by omega, show ¬ q = q - 1 by omega,
          show ¬ q = q - 2 by omega, show ¬ q = q - 3 by omega, show ¬ q + 2 = q by omega,
          show ¬ q + 3 = q by omega, if_false]
        rw [← hE]; ring
      by_cases r1 : (r : ℕ) + 1 = q
      · have : (r : ℕ) = q - 1 := by omega
        simp only [this, if_true, show ¬ q - 1 = q by omega, show ¬ q - 1 = q - 2 by omega,
          show ¬ q - 1 = q - 3 by omega, show q - 1 + 1 = q by omega,
          show ¬ q - 1 + 2 = q by omega, show ¬ q - 1 + 3 = q by omega, if_false]
        ring
      by_cases r2 : (r : ℕ) + 2 = q
      · have : (r : ℕ) = q - 2 := by omega
        simp only [this, if_true, show ¬ q - 2 = q by omega, show ¬ q - 2 = q - 1 by omega,
          show ¬ q - 2 = q - 3 by omega, show ¬ q - 2 + 1 = q by omega,
          show q - 2 + 2 = q by omega, show ¬ q - 2 + 3 = q by omega, if_false]
        obtain ⟨t, ht⟩ : ∃ t, Ee b S o (q - 2) = Ee b S o (q - 1) + t := ⟨_, (Nat.add_sub_cancel' m2).symm⟩
        rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
      by_cases r3 : (r : ℕ) + 3 = q
      · have : (r : ℕ) = q - 3 := by omega
        simp only [this, if_true, show ¬ q - 3 = q by omega, show ¬ q - 3 = q - 1 by omega,
          show ¬ q - 3 = q - 2 by omega, show ¬ q - 3 + 1 = q by omega,
          show ¬ q - 3 + 2 = q by omega, show q - 3 + 3 = q by omega, if_false]
        obtain ⟨t, ht⟩ : ∃ t, Ee b S o (q - 3) = Ee b S o (q - 1) + t := ⟨_, (Nat.add_sub_cancel' m3).symm⟩
        rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
      simp only [r0, r1, r2, r3, show ¬ (r : ℕ) = q - 1 by omega, show ¬ (r : ℕ) = q - 2 by omega,
        show ¬ (r : ℕ) = q - 3 by omega, if_false]
      ring
    · rw [cP_low (by omega)]
      have m2 := Ee_mono (b := b) (S := S) (o := o) (show q - 2 ≤ q - 1 by omega)
      by_cases r0 : (r : ℕ) = q
      · simp only [r0, if_true, show ¬ q + 1 = q by omega, show ¬ q = q - 1 by omega,
          show ¬ q = q - 2 by omega, show ¬ q + 2 = q by omega, show ¬ q + 3 = q by omega, if_false]
        rw [← hE]; ring
      by_cases r1 : (r : ℕ) + 1 = q
      · have : (r : ℕ) = q - 1 := by omega
        simp only [this, if_true, show ¬ q - 1 = q by omega, show ¬ q - 1 = q - 2 by omega,
          show q - 1 + 1 = q by omega, show ¬ q - 1 + 2 = q by omega, show ¬ q - 1 + 3 = q by omega,
          if_false]
        ring
      by_cases r2 : (r : ℕ) + 2 = q
      · have : (r : ℕ) = q - 2 := by omega
        simp only [this, if_true, show ¬ q - 2 = q by omega, show ¬ q - 2 = q - 1 by omega,
          show ¬ q - 2 + 1 = q by omega, show q - 2 + 2 = q by omega, show ¬ q - 2 + 3 = q by omega,
          if_false]
        obtain ⟨t, ht⟩ : ∃ t, Ee b S o (q - 2) = Ee b S o (q - 1) + t := ⟨_, (Nat.add_sub_cancel' m2).symm⟩
        rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
      simp only [r0, r1, r2, show ¬ (r : ℕ) + 3 = q by omega, show ¬ (r : ℕ) = q - 1 by omega,
        show ¬ (r : ℕ) = q - 2 by omega, if_false]
      ring
  · rw [cP_low (by omega), cP_low (by omega)]
    by_cases r0 : (r : ℕ) = q
    · simp only [r0, if_true, show ¬ q + 1 = q by omega, show ¬ q = q - 1 by omega,
        show ¬ q + 2 = q by omega, show ¬ q + 3 = q by omega, if_false]
      rw [← hE]; ring
    by_cases r1 : (r : ℕ) + 1 = q
    · have : (r : ℕ) = q - 1 := by omega
      simp only [this, if_true, show ¬ q - 1 = q by omega, show q - 1 + 1 = q by omega,
        show ¬ q - 1 + 2 = q by omega, show ¬ q - 1 + 3 = q by omega, if_false]
      ring
    simp only [r0, r1, show ¬ (r : ℕ) + 2 = q by omega, show ¬ (r : ℕ) + 3 = q by omega,
      show ¬ (r : ℕ) = q - 1 by omega, if_false]
    ring

/- **極限 `ε = 0` での割った第二因子。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem FPp_eval0 {K : ℕ} {q : ℕ} (hq : isNum b S q) (hqQ : q ≤ Qm b S o)
    (hbpos : ∀ j, j < S → 1 ≤ b j) (hlam : ∀ h, lam h ≠ 0) (h : Fin P) (r : Fin K) :
    (FPp (θ := θ) (lam := lam) b S o q h r).eval 0 =
      (if (r : ℕ) = q then -(θ h ^ 4) / lam h else 0) + (if (r : ℕ) + 1 = q then θ h ^ 4 else 0) +
      (open Classical in if (r : ℕ) + 2 = q ∧ ¬ isNum b S (q - 1) then θ h ^ 2 else 0) := by
  classical
  have hcnt : ∀ q', q' ≤ Qm b S o → cntP b S q' ≤ cntP b S (Qm b S o) := fun q' hq' =>
    cntP_mono hq'
  have h3 : (if (r : ℕ) + 3 = q then (X : ℂ[X]) ^ (Ee b S o (q - 3) - Ee b S o (q - 1))
      else 0).eval 0 = 0 := by
    split_ifs with hr
    · have hq3 : 3 ≤ q := by omega
      have hb := hcnt (q - 1) (by omega)
      have hpos : 0 < Ee b S o (q - 3) - Ee b S o (q - 1) := by
        rcases not_two_nonnum hbpos hq hq3 with h1 | h2
        · have hs := cntP_succ (b := b) (S := S) (q - 2)
          rw [show q - 2 + 1 = q - 1 by omega, if_pos h1] at hs
          have := cntP_mono (b := b) (S := S) (show q - 3 ≤ q - 2 by omega)
          unfold Ee; omega
        · have hs := cntP_succ (b := b) (S := S) (q - 3)
          rw [show q - 3 + 1 = q - 2 by omega, if_pos h2] at hs
          have := cntP_mono (b := b) (S := S) (show q - 2 ≤ q - 1 by omega)
          unfold Ee; omega
      simp [zero_pow (by omega : Ee b S o (q - 3) - Ee b S o (q - 1) ≠ 0)]
    · simp
  simp only [FPp, eval_add]
  rw [h3, add_zero]
  congr 1
  · congr 1
    · split_ifs <;> simp [QP_eval0 hlam]
    · split_ifs <;> simp [sP_eval0, ← pow_mul]
  · by_cases hr : (r : ℕ) + 2 = q
    · have hq2 : 2 ≤ q := by omega
      rw [if_pos hr]
      have hb := hcnt (q - 1) (by omega)
      by_cases hn : isNum b S (q - 1)
      · rw [if_neg (fun h' => h'.2 hn)]
        have hs := cntP_succ (b := b) (S := S) (q - 2)
        rw [show q - 2 + 1 = q - 1 by omega, if_pos hn] at hs
        have : 0 < Ee b S o (q - 2) - Ee b S o (q - 1) := by unfold Ee; omega
        simp [zero_pow (by omega : Ee b S o (q - 2) - Ee b S o (q - 1) ≠ 0)]
      · rw [if_pos ⟨hr, hn⟩]
        have hs := cntP_succ (b := b) (S := S) (q - 2)
        rw [show q - 2 + 1 = q - 1 by omega, if_neg hn] at hs
        have : Ee b S o (q - 2) - Ee b S o (q - 1) = 0 := by unfold Ee; omega
        simp [this, sP_eval0]
    · rw [if_neg hr, if_neg (fun h' => hr h'.1)]; simp

end RectangularH3.DuetU2
end

/- DuetU2.SmallC -/
section
/-!
# 第8.40節：通常列と速度 `x⁴ - x`（P < 2l）

* 基本点の積 `H_0 = ∏_{j<p} (T - s_j)` を `ε` の多項式を係数とする多項式 `Hb` とし、
  `P_ν(s_h)` を `ε` の多項式 `PbE ν (s_h)` で表す（`PbE_eval`）。
* 通常列 `Y_h = f(s_h) + Σ_{ν ≥ o} c_ν P_ν(s_h)`（`f(x) = Σ_{ρ<o} x^ρ e_{K-o+ρ}`）を
  `ε` の多項式 `YP` で表し、`ε` での値が `Σ_ν P_ν(s_h) c_ν` に一致すること（`YP_eval`）、
  `ε = 0` で `f(τ_h)` になること（`YP_eval0`）。
* 速度 `v = s⁴ - s` の比は `divDiff 4 - 1`（`ratio_quartic`）。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Lagrange

variable {P p : ℕ} (hp : p ≤ P) (θ lam : Fin P → ℂ)

/- 基本点の積（係数は `ε` の多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Hb : (ℂ[X])[X] := nodal univ (fun j : Fin p => sP θ lam (Fin.castLE hp j))

/- `P_ν(y)`（`ε` の多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def PbE (ν : ℕ) (y : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (ν + 1), (Hb hp θ lam).coeff (p - ν + i) * y ^ i

/- `ε` での基本点。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def tbE (ε : ℂ) : Fin p → ℂ := fun j => (sP θ lam (Fin.castLE hp j)).eval ε

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Hb_map (ε : ℂ) : (Hb hp θ lam).map (evalRingHom ε) = H0 (tbE hp θ lam ε) := by
  simp only [Hb, H0, nodal_eq, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, tbE,
    coe_evalRingHom]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem PbE_eval (ε : ℂ) (ν : ℕ) (y : ℂ[X]) :
    (PbE hp θ lam ν y).eval ε = (Pb (H0 (tbE hp θ lam ε)) p ν).eval (y.eval ε) := by
  simp only [PbE, Pb, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, ← Hb_map hp θ lam ε,
    coeff_map, coe_evalRingHom]

variable (b : ℕ → ℕ) (S o : ℕ)

/- 通常多項式 `f(y) = Σ_{ρ<o} y^ρ e_{K-o+ρ}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def fP {K : ℕ} (y : ℂ[X]) : Fin K → ℂ[X] :=
  fun r => ∑ ρ ∈ range o, if (r : ℕ) = startP b S + b S + 2 - o + ρ then y ^ ρ else 0

/- 通常列（`ε` の多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def YP {K : ℕ} (h : Fin P) : Fin K → ℂ[X] :=
  fun r => fP b S o (sP θ lam h) r +
    ∑ ν ∈ (range p).filter (fun ν => o ≤ ν), cP b S o ν r * PbE hp θ lam ν (sP θ lam h)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cP_eval0 {K : ℕ} (a : ℕ) (r : Fin K) : (cP (K := K) b S o a r).eval 0 = 0 := by
  unfold cP
  split_ifs with h
  · have := Ee_ge_one (b := b) (S := S) (o := o) h.2.1
    simp [zero_pow (by omega : Ee b S o (a - (o + 2)) ≠ 0)]
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem YP_eval0 {K : ℕ} (h : Fin P) (r : Fin K) :
    (YP hp θ lam b S o h r).eval 0 =
      ∑ ρ ∈ range o, if (r : ℕ) = startP b S + b S + 2 - o + ρ then (θ h ^ 2) ^ ρ else 0 := by
  simp only [YP, fP, eval_add, eval_finsetSum, eval_mul, cP_eval0, zero_mul, sum_const_zero,
    add_zero]
  refine sum_congr rfl (fun ρ _ => ?_)
  split_ifs <;> simp [sP_eval0]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem YP_eval {K : ℕ} (hop : o ≤ p) (ε : ℂ) (cord : ℕ → Fin K → ℂ)
    (hcord : ∀ x : ℂ, ∑ s ∈ range o, (Pb (H0 (tbE hp θ lam ε)) p s).eval x • cord s =
      ∑ ρ ∈ range o, x ^ ρ • (ecol (startP b S + b S + 2 - o + ρ) : Fin K → ℂ))
    (h : Fin P) (r : Fin K) :
    (YP hp θ lam b S o h r).eval ε =
      Yat (tbE hp θ lam ε) (fun ν => if ν < o then cord ν else fun r => (cP b S o ν r).eval ε)
        ((sP θ lam h).eval ε) r := by
  classical
  simp only [Yat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sum_filter_add_sum_filter_not (range p) (fun ν => ν < o)]
  have hlow : (range p).filter (fun ν => ν < o) = range o := by
    ext ν; simp only [mem_filter, mem_range]; omega
  rw [hlow]
  have hhigh : (range p).filter (fun ν => ¬ ν < o) = (range p).filter (fun ν => o ≤ ν) := by
    ext ν; simp only [mem_filter, mem_range]; omega
  rw [hhigh]
  simp only [YP, eval_add, eval_finsetSum, eval_mul, PbE_eval]
  congr 1
  · have := congrFun (hcord ((sP θ lam h).eval ε)) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [sum_congr rfl (fun ν hν => by rw [if_pos (mem_range.mp hν)]), this]
    simp only [fP, eval_finsetSum]
    refine sum_congr rfl (fun ρ _ => ?_)
    simp only [ecol]
    split_ifs <;> simp
  · refine sum_congr rfl (fun ν hν => ?_)
    rw [if_neg (by simp only [mem_filter] at hν; omega)]
    ring

/- 速度 `v = s⁴ - s`、対角に微分値 `4 s³ - 1` を入れた比。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ratio_quartic (s : Fin P → ℂ) (hs : Function.Injective s) (h j : Fin P) :
    ratio s (fun h => s h ^ 4 - s h) (fun h => 4 * s h ^ 3 - 1) h j = divDiff 4 (s j) (s h) - 1 := by
  unfold ratio divDiff
  by_cases hj : j = h
  · subst hj; simp
  · rw [if_neg hj, if_neg (fun e => hj (hs e))]
    have : s j - s h ≠ 0 := sub_ne_zero.mpr (fun e => hj (hs e))
    field_simp
    ring

end RectangularH3.DuetU2
end

/- DuetU2.SmallD -/
section
/-!
# 第8.40節：極限の列族の階数（P < 2l）

列族（通常列 `Y_h ⊗ z_h` と、番号付きの位置 `q` の差商列 `F_{q,h} ⊗ z_h`）を `ε` の多項式で書き
（`VP`）、`ε^{E(q-1)}` で割った族 `VPp` の `ε = 0` での値の張る次元が `K l - B₀` 以上であること
（`small_lower`）を示す。消滅形式 `X` から評価ベクトル `x_q = Σ_m ζ_{h m} X(q, m) ∈ ker N_e` を作ると
極限の関係（`LimRel`）を満たし、`SmallB` により固有基底の (72) の解へ単射に移る。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

variable {P p l v K : ℕ}

/- 番号付きの位置の集合。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def NsetP (b : ℕ → ℕ) (S o : ℕ) : Finset ℕ :=
  open Classical in (range (Qm b S o + 1)).filter (isNum b S)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem card_NsetP (b : ℕ → ℕ) (S o : ℕ) : (NsetP b S o).card = cntP b S (Qm b S o) := by
  classical
  unfold NsetP cntP; congr 1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mem_NsetP {b : ℕ → ℕ} {S o q : ℕ} : q ∈ NsetP b S o ↔ q ≤ Qm b S o ∧ isNum b S q := by
  classical
  unfold NsetP; simp only [mem_filter, mem_range]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

variable (hp : p ≤ P) (θ lam : Fin P → ℂ) (b : ℕ → ℕ) (S o : ℕ) (ζ : Fin P → Fin l → ℂ)

/- 列族の添字。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev KIdx := Fin P ⊕ (NsetP b S o × Fin P)

/- 列族（`ε` の多項式）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def VP : KIdx (P := P) b S o → Fin K × Fin l → ℂ[X]
  | Sum.inl h => fun x => YP hp θ lam b S o h x.1 * C (ζ h x.2)
  | Sum.inr (q, h) => fun x => FP (θ := θ) (lam := lam) b S o q h x.1 * C (ζ h x.2)

/- 割った列族。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def VPp : KIdx (P := P) b S o → Fin K × Fin l → ℂ[X]
  | Sum.inl h => fun x => YP hp θ lam b S o h x.1 * C (ζ h x.2)
  | Sum.inr (q, h) => fun x => FPp (θ := θ) (lam := lam) b S o q h x.1 * C (ζ h x.2)

/- 冪。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def eP : KIdx (P := P) b S o → ℕ
  | Sum.inl _ => 0
  | Sum.inr (q, _) => Ee b S o ((q : ℕ) - 1)

variable {θ lam b S o ζ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem VP_eq (hθ : ∀ h, θ h ^ 3 = 1) (k : KIdx (P := P) b S o) (x : Fin K × Fin l) :
    VP (K := K) hp θ lam b S o ζ k x = X ^ eP b S o k * VPp hp θ lam b S o ζ k x := by
  rcases k with h | ⟨q, h⟩
  · simp [VP, VPp, eP]
  · simp only [VP, VPp, eP]
    obtain ⟨hqQ, hqn⟩ := mem_NsetP.mp q.2
    rw [FP_eq hqn hqQ hθ]; ring

/- 評価ベクトル `x_q(h) = Σ_m ζ_{h m} X(q, m)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def xOf (ζ : Fin P → Fin l → ℂ) (X : Fin K × Fin l → ℂ) (q : ℕ) (h : Fin P) : ℂ :=
  if hq : q < K then ∑ m, ζ h m * X (⟨q, hq⟩, m) else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_fin_ite (f : Fin K → ℂ) (n : ℕ) (a : ℂ) (hn : n < K) :
    ∑ r : Fin K, (if (r : ℕ) = n then a else 0) * f r = a * f ⟨n, hn⟩ := by
  rw [Fintype.sum_eq_single ⟨n, hn⟩ (fun r hr => by
    rw [if_neg (fun h => hr (Fin.ext h)), zero_mul])]
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dot_xOf (X : Fin K × Fin l → ℂ) (y : Fin K → ℂ) (h : Fin P) :
    X ⬝ᵥ (fun x => y x.1 * ζ h x.2) = ∑ r : Fin K, y r * xOf ζ X r h := by
  rw [dot_tensor]
  refine sum_congr rfl (fun r _ => ?_)
  simp [xOf, r.2, dotProduct]

/- **極限の消滅形式は極限の関係を満たす。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem limrel_of_ann (hK : K = startP b S + b S + 2) (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hθ : ∀ h, θ h ^ 3 = 1) (hlam : ∀ h, lam h ≠ 0) (Ne : Fin v → Fin P → ℂ)
    (hζU : ∀ m c, ∑ h, Ne c h * ζ h m = 0) (X : Fin K × Fin l → ℂ)
    (hX : X ∈ ann (Set.range fun k => fun x => (VPp (K := K) hp θ lam b S o ζ k x).eval 0)) :
    LimRel b S o lam θ Ne (xOf ζ X) := by
  classical
  have hθ0 : ∀ h, θ h ≠ 0 := fun h h0 => by have := hθ h; rw [h0] at this; norm_num at this
  have hθ6 : ∀ h, θ h ^ 6 = 1 := fun h => by rw [show 6 = 3 * 2 by rfl, pow_mul, hθ h, one_pow]
  have hθ4 : ∀ h, θ h ^ 4 = θ h := fun h => by rw [show 4 = 3 + 1 by rfl, pow_add, hθ h, one_mul, pow_one]
  have hvan : ∀ k, X ⬝ᵥ (fun x => (VPp (K := K) hp θ lam b S o ζ k x).eval 0) = 0 :=
    fun k => (mem_ann.mp hX) _ ⟨k, rfl⟩
  have ho3 : o ≤ startP b S + b S + 2 := by
    rcases ho with ⟨rfl, -⟩ | ⟨rfl, -, hS1⟩
    · omega
    · have := startP_ge b S; omega
  refine ⟨fun q hq c => ?_, fun h => ?_, fun i hi m hm1 hm h => ?_⟩
  · -- `x_q ∈ ker N_e`
    simp only [xOf, show q < K by omega, dif_pos, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero (fun m _ => ?_)
    rw [← zero_mul (X (⟨q, by omega⟩, m)), ← hζU m c, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  · -- 通常列
    have := hvan (Sum.inl h)
    have e : (fun x : Fin K × Fin l => (VPp (K := K) hp θ lam b S o ζ (Sum.inl h) x).eval 0) =
        fun x => (YP hp θ lam b S o h x.1).eval 0 * ζ h x.2 := by
      funext x; simp [VPp]
    rw [e, dot_xOf (ζ := ζ) X (fun r => (YP hp θ lam b S o h r).eval 0) h] at this
    simp only [YP_eval0, sum_mul, ite_mul, zero_mul] at this
    rw [sum_comm] at this
    rw [← this]
    refine sum_congr rfl (fun ρ hρ => ?_)
    have hρ' : startP b S + b S + 2 - o + ρ < K := by have := mem_range.mp hρ; omega
    rw [Fintype.sum_eq_single ⟨_, hρ'⟩ (fun r hr => by rw [if_neg (fun h' => hr (Fin.ext h'))])]
    simp [xOf, hρ']
  · -- 番号付きの位置
    set q := startP b i + m with hqdef
    have hqn : isNum b S q := isNum_mid hi hm1 hm
    have hqQ : q ≤ Qm b S o := by
      unfold Qm
      rcases ho with ⟨rfl, -⟩ | ⟨rfl, hb0, hS1⟩
      · have : startP b i + b i ≤ startP b S + b S := by
          rcases Nat.lt_or_ge i S with h' | h'
          · have := startP_mono b (show i + 1 ≤ S by omega); rw [startP_succ] at this; omega
          · rw [show i = S by omega]
        omega
      · have hiS : i < S := by
          by_contra h'; have : i = S := by omega
          subst this; omega
        have := startP_mono b (show i + 1 ≤ S by omega); rw [startP_succ] at this; omega
    have hqK : q < K := by unfold Qm at hqQ; omega
    have hv := hvan (Sum.inr (⟨q, mem_NsetP.mpr ⟨hqQ, hqn⟩⟩, h))
    have e : (fun x : Fin K × Fin l =>
        (VPp (K := K) hp θ lam b S o ζ (Sum.inr (⟨q, mem_NsetP.mpr ⟨hqQ, hqn⟩⟩, h)) x).eval 0) =
        fun x => (FPp (θ := θ) (lam := lam) b S o q h x.1).eval 0 * ζ h x.2 := by
      funext x; simp [VPp]
    rw [e, dot_xOf (ζ := ζ) X (fun r => (FPp (θ := θ) (lam := lam) b S o q h r).eval 0) h] at hv
    simp only [FPp_eval0 hqn hqQ hbpos hlam, add_mul, sum_add_distrib, ite_mul, zero_mul] at hv
    have hq1 : 1 ≤ q := by omega
    -- 三つの和を評価する
    have s1 : ∑ r : Fin K, (if (r : ℕ) = q then -(θ h ^ 4) / lam h * xOf ζ X r h else 0) =
        -(θ h ^ 4) / lam h * xOf ζ X q h := by
      rw [Fintype.sum_eq_single ⟨q, hqK⟩ (fun r hr => by rw [if_neg (fun h' => hr (Fin.ext h'))])]
      simp [xOf, hqK]
    have s2 : ∑ r : Fin K, (if (r : ℕ) + 1 = q then θ h ^ 4 * xOf ζ X r h else 0) =
        θ h ^ 4 * xOf ζ X (q - 1) h := by
      rw [Fintype.sum_eq_single ⟨q - 1, by omega⟩ (fun r hr => by
        rw [if_neg (fun h' => hr (Fin.ext (by simp; omega)))])]
      simp [xOf, show q - 1 < K by omega, show q - 1 + 1 = q by omega]
    have s3 : ∑ r : Fin K, (if (r : ℕ) + 2 = q ∧ ¬ isNum b S (q - 1) then θ h ^ 2 * xOf ζ X r h else 0) =
        if m = 1 ∧ 1 ≤ i then θ h ^ 2 * xOf ζ X (startP b i - 1) h else 0 := by
      have hiff : (2 ≤ q ∧ ¬ isNum b S (q - 1)) ↔ (m = 1 ∧ 1 ≤ i) := by
        rw [hqdef, isNum_pred_iff hi hm1 hm]
        have := startP_ge b i
        constructor
        · rintro ⟨h2, h3⟩
          refine ⟨by omega, ?_⟩
          by_contra hi0
          have : i = 0 := by omega
          subst this; simp [startP] at h2; omega
        · rintro ⟨rfl, hi1⟩; omega
      by_cases hc : m = 1 ∧ 1 ≤ i
      · rw [if_pos hc]
        have h2 := (hiff.mpr hc).1
        rw [Fintype.sum_eq_single ⟨q - 2, by omega⟩ (fun r hr => by
          rw [if_neg (fun h' => hr (Fin.ext (by simp; omega)))])]
        simp only [show q - 2 + 2 = q by omega, (hiff.mpr hc).2, not_false_eq_true, and_self, if_true]
        simp [xOf, show q - 2 = startP b i - 1 by omega]
      · rw [if_neg hc]
        refine sum_eq_zero (fun r _ => if_neg (fun h' => hc (hiff.mp ⟨by omega, h'.2⟩)))
    rw [s1, s2, s3] at hv
    rw [show startP b i + m - 1 = q - 1 by omega]
    have hLL : lam h * (lam h)⁻¹ = 1 := mul_inv_cancel₀ (hlam h)
    have e6 := hθ6 h
    have e4 := hθ4 h
    by_cases hc : m = 1 ∧ 1 ≤ i
    · rw [if_pos hc] at hv ⊢
      linear_combination (-(lam h) * θ h ^ 2) * hv + (lam h * xOf ζ X (q - 1) h - xOf ζ X q h) * e6 +
        lam h * xOf ζ X (startP b i - 1) h * e4 + (-(θ h ^ 6) * xOf ζ X q h) * hLL
    · rw [if_neg hc] at hv ⊢
      linear_combination (-(lam h) * θ h ^ 2) * hv + (lam h * xOf ζ X (q - 1) h - xOf ζ X q h) * e6 +
        (-(θ h ^ 6) * xOf ζ X q h) * hLL

end RectangularH3.DuetU2
end

/- DuetU2.SmallCore -/
section
/-!
# 第8.40節：P < 2l の場合の列族の構成（補題8.5 第二主張の核心）

`small_lower`：極限の列族の張る次元は `K l - B₀` 以上（`B₀` は固有基底の (72) の解空間の次元の上界）。
`small_core`：有限個を除く `ε ≠ 0` で、傾き `s_h(ε)`、速度 `s_h⁴ - s_h`、`Y_h = Σ_ν c_ν P_ν(s_h)`、
第三ベクトル `ζ_h`、係数空間 `W = span{w_{o+2+q} : q 番号付き}` の族 (69) の張る次元は `K l - B₀` 以上。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

variable {P p l v K : ℕ}

/- 係数抽出の形式は相異なる指数で一次独立。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wForm_li {p : ℕ} (tb : Fin p → ℂ) (htb : Function.Injective tb) {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (ha : Function.Injective a) (hap : ∀ i, a i < p) :
    LinearIndependent ℂ (fun i => wForm tb (a i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  have key : ∀ i, ∑ h, wForm tb (a i) h * (tb h ^ 0 * (Pb (H0 tb) p (a i0)).eval (tb h)) =
      if a i0 + 0 = a i then 1 else 0 := fun i =>
    wForm_identity tb htb (a i0) 0 (a i) (hap i0) (Nat.zero_le _) (hap i)
  have hsum : ∑ i, g i * (∑ h, wForm tb (a i) h * (tb h ^ 0 * (Pb (H0 tb) p (a i0)).eval (tb h))) = 0 := by
    have : ∀ h, ∑ i, g i * wForm tb (a i) h = 0 := fun h => by
      have := congrFun hg h
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero (fun h _ => ?_)
    rw [← zero_mul (tb h ^ 0 * eval (tb h) (Pb (H0 tb) p (a i0))), ← this h, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  simp only [key, add_zero, mul_ite, mul_one, mul_zero] at hsum
  rw [Fintype.sum_eq_single i0 (fun i hi => if_neg (fun h => hi (ha h).symm))] at hsum
  simpa using hsum

variable (hp : p ≤ P) {θ lam : Fin P → ℂ} {b : ℕ → ℕ} {S o : ℕ} {ζ : Fin P → Fin l → ℂ}

/- **極限の列族の階数。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem small_lower (hK : K = startP b S + b S + 2) (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hθ : ∀ h, θ h ^ 3 = 1) (hlam : ∀ h, lam h ≠ 0) (Ne : Fin v → Fin P → ℂ)
    (hζU : ∀ m c, ∑ h, Ne c h * ζ h m = 0)
    (hζli : ∀ y : Fin l → ℂ, (∀ h, ∑ m, ζ h m * y m = 0) → y = 0) (B0 : ℕ)
    (hB0 : finrank ℂ (Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b) ≤ B0) :
    K * l - B0 ≤ finrank ℂ (span ℂ (Set.range fun k => fun x =>
      (VPp (K := K) hp θ lam b S o ζ k x).eval 0)) := by
  set A := ann (Set.range fun k => fun x => (VPp (K := K) hp θ lam b S o ζ k x).eval 0) with hAdef
  let Φ : (Fin K × Fin l → ℂ) →ₗ[ℂ] (Fin (S + 1) × Fin P → ℂ) :=
    { toFun := fun X => Zof b S θ (xOf ζ X)
      map_add' := fun X Y => by
        funext ih
        simp only [Zof, xOf, Pi.add_apply]
        split_ifs <;> simp [mul_add, sum_add_distrib] <;> ring
      map_smul' := fun c X => by
        funext ih
        simp only [Zof, xOf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp only [mul_left_comm _ c, ← mul_sum, mul_add, add_zero, mul_zero] <;> ring }
  have hmem : ∀ X ∈ A, Φ X ∈ Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b := fun X hX =>
    zof_mem hθ hbpos ho (limrel_of_ann hp hK hbpos ho hθ hlam Ne hζU X hX)
  let Ψ : A →ₗ[ℂ] Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b :=
    LinearMap.codRestrict _ (Φ.comp A.subtype) (fun X => hmem X.1 X.2)
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have h0 : Φ X.1 = 0 := congrArg Subtype.val hX
    have hx := zof_inj hθ hbpos ho (limrel_of_ann hp hK hbpos ho hθ hlam Ne hζU X.1 X.2) h0
    apply Subtype.ext
    funext x
    have hq := congrFun (hx x.1 (by rw [← hK]; exact x.1.2))
    have hy := hζli (fun m => X.1 (x.1, m)) (fun h => by
      have := hq h
      simpa [xOf, x.1.2] using this)
    exact congrFun hy x.2
  have hA : finrank ℂ A ≤ B0 := (LinearMap.finrank_le_finrank_of_injective hinj).trans hB0
  have := le_finrank_span (Set.range fun k => fun x =>
    (VPp (K := K) hp θ lam b S o ζ k x).eval 0) B0 hA
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  exact this

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem divDiff_one (x y : ℂ) : divDiff 1 x y = 1 := by
  unfold divDiff
  split_ifs with h
  · simp
  · rw [pow_one, pow_one, div_self (sub_ne_zero.mpr h)]

/- **P < 2l の場合の列族の構成。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem small_core (hK : K = startP b S + b S + 2) (hKp : K + 3 ≤ p)
    (hbpos : ∀ j, j < S → 1 ≤ b j)
    (ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S))
    (hθ : ∀ h, θ h ^ 3 = 1) (hlam : ∀ h, lam h ≠ 0) (Ne : Fin v → Fin P → ℂ)
    (hζU : ∀ m c, ∑ h, Ne c h * ζ h m = 0)
    (hζli : ∀ y : Fin l → ℂ, (∀ h, ∑ m, ζ h m * y m = 0) → y = 0) (B0 : ℕ)
    (hB0 : finrank ℂ (Sol72 S (fun i c h => Ne c h * lam h ^ i)
      (fun j c h => Ne c h * θ h * lam h ^ b j) b) ≤ B0) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = cntP b S (Qm b S o) ∧
      K * l - B0 ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  classical
  have ho3 : o ≤ 3 := by rcases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hop : o ≤ p := by omega
  have hoK : o ≤ startP b S + b S + 2 := by
    rcases ho with ⟨rfl, -⟩ | ⟨rfl, -, hS1⟩
    · omega
    · have := startP_ge b S; omega
  -- 傾きが重なる ε の有限集合
  set T' : Finset ℂ := univ.biUnion (fun hh : Fin P × Fin P =>
    if hh.1 = hh.2 then ∅ else (sP θ lam hh.1 - sP θ lam hh.2).roots.toFinset) with hT'
  obtain ⟨ε, hεT, -, hrank⟩ := exists_finrank_span_ge_of_limit (VP (K := K) hp θ lam b S o ζ)
    (VPp hp θ lam b S o ζ) (eP b S o) (VP_eq hp hθ) T'
  set sε : Fin P → ℂ := fun h => (sP θ lam h).eval ε with hsε
  have hsinj : Function.Injective sε := by
    intro h h' he
    by_contra hne
    apply hεT
    refine mem_biUnion.mpr ⟨(h, h'), mem_univ _, ?_⟩
    simp only [hne, if_false, Multiset.mem_toFinset]
    rw [mem_roots (sub_ne_zero.mpr (sP_injective h h' hne)), IsRoot, eval_sub]
    exact sub_eq_zero.mpr he
  set tb := tbE hp θ lam ε with htbdef
  have htb : Function.Injective tb := fun a c hac =>
    Fin.castLE_injective hp (hsinj hac)
  obtain ⟨cord, hcord⟩ := ord_coeffs tb K (startP b S + b S + 2 - o) o hop
  set cfull : ℕ → Fin K → ℂ := fun ν => if ν < o then cord ν else fun r => (cP b S o ν r).eval ε
    with hcfull
  -- 係数空間
  set aN : NsetP b S o → ℕ := fun q => o + 2 + q with haN
  have haNp : ∀ q, aN q < p := fun q => by
    have := (mem_NsetP.mp q.2).1; unfold Qm at this; simp only [haN]; omega
  set W : Submodule ℂ (Fin p → ℂ) := span ℂ (Set.range fun q : NsetP b S o => wForm tb (aN q))
    with hWdef
  have hWrank : finrank ℂ W = cntP b S (Qm b S o) := by
    rw [hWdef, finrank_span_eq_card (wForm_li tb htb aN (fun q q' h => Subtype.ext (by
      simp only [haN] at h; omega)) haNp), Fintype.card_coe, card_NsetP]
  refine ⟨sε, fun h => sε h ^ 4 - sε h, fun h => 4 * sε h ^ 3 - 1, fun h => Yat tb cfull (sε h), ζ, W,
    hsinj, hWrank, ?_⟩
  set fam := family69 hp sε (fun h => sε h ^ 4 - sε h) (fun h => 4 * sε h ^ 3 - 1)
    (fun h => Yat tb cfull (sε h)) ζ W with hfam
  let fl : (Fin K → Fin l → ℂ) →ₗ[ℂ] (Fin K × Fin l → ℂ) :=
    (LinearEquiv.curry ℂ ℂ (Fin K) (Fin l)).symm.toLinearMap
  have hsub : Set.range (fun k => fun x => (VP (K := K) hp θ lam b S o ζ k x).eval ε) ⊆ fl '' fam := by
    rintro _ ⟨k, rfl⟩
    rcases k with h | ⟨q, h⟩
    · refine ⟨tensor (Yat tb cfull (sε h)) (ζ h), Or.inl ⟨h, rfl⟩, ?_⟩
      funext x
      show Yat tb cfull (sε h) x.1 * ζ h x.2 = _
      simp only [VP, eval_mul, eval_C]
      rw [YP_eval hp θ lam b S o hop ε cord hcord h x.1]
    · have hq := mem_NsetP.mp q.2
      have hq1 : 1 ≤ (q : ℕ) := num_pos hq.2
      have hWm : wForm tb (aN q) ∈ W := subset_span ⟨q, rfl⟩
      refine ⟨tensor (∑ j : Fin p, (wForm tb (aN q) j *
          ratio sε (fun h => sε h ^ 4 - sε h) (fun h => 4 * sε h ^ 3 - 1) h (Fin.castLE hp j)) •
          Yat tb cfull (sε (Fin.castLE hp j))) (ζ h), Or.inr ⟨h, _, hWm, rfl⟩, ?_⟩
      funext x
      show (∑ j : Fin p, (wForm tb (aN q) j *
          ratio sε (fun h => sε h ^ 4 - sε h) (fun h => 4 * sε h ^ 3 - 1) h (Fin.castLE hp j)) •
          Yat tb cfull (sε (Fin.castLE hp j))) x.1 * ζ h x.2 = _
      simp only [VP, eval_mul, eval_C]
      congr 1
      have hY : ∀ j : Fin p, Yat tb cfull (sε (Fin.castLE hp j)) = Yvec tb cfull j := fun j => rfl
      simp only [ratio_quartic sε hsinj, hY]
      have hsplit : (∑ j : Fin p, (wForm tb (aN q) j * (divDiff 4 (sε (Fin.castLE hp j)) (sε h) - 1)) •
          Yvec tb cfull j) = (∑ j : Fin p, wForm tb (aN q) j •
            (divDiff 4 (tb j) (sε h) • Yvec tb cfull j)) -
          ∑ j : Fin p, wForm tb (aN q) j • (divDiff 1 (tb j) (sε h) • Yvec tb cfull j) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        rw [divDiff_one, one_smul, smul_smul, ← sub_smul, mul_sub, mul_one]; rfl
      rw [hsplit, second_factor tb htb cfull 4 (aN q) (by simp only [haN]; omega) (haNp q),
        second_factor tb htb cfull 1 (aN q) (by simp only [haN]; omega) (haNp q)]
      have hc : ∀ t, t ≤ 3 → cfull (aN q - t) = fun r => (cP b S o (aN q - t) r).eval ε := by
        intro t ht
        simp only [hcfull, haN]
        rw [if_neg (by omega)]
      simp only [sum_range_succ, sum_range_zero, zero_add, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
      simp only [FP, eval_add, eval_mul, eval_sub, eval_pow, eval_one, haN]
      simp only [Nat.sub_zero]
      ring
  calc K * l - B0 ≤ _ := small_lower hp hK hbpos ho hθ hlam Ne hζU hζli B0 hB0
    _ ≤ _ := hrank
    _ ≤ finrank ℂ (span ℂ (fl '' fam)) := Submodule.finrank_mono (span_mono hsub)
    _ = finrank ℂ (span ℂ fam) := by
      rw [Submodule.span_image]
      exact LinearEquiv.finrank_map_eq (LinearEquiv.curry ℂ ℂ (Fin K) (Fin l)).symm _

end RectangularH3.DuetU2
end

/- DuetU2.Count72 -/
section
/-!
# 第8.41〜8.43節：η = 0 の連立系 (72) の次元

`ℂ^P = V^{k+1} ⊕ ℂ^w`（`V = ℂ^v`、`P = (k+1)v + w`）を指標 `Idx = (Fin (k+1) × Fin v) ⊕ Fin w` で表す。
`N(x, y) = Σ x_i + J y`（`J` は末尾 `w` 座標への埋め込み）、`D₀` は成分 `i` に `α_i`、`y` に `α_*` を掛ける。
η = 0 での出力 `C₀ = B₁x₁ + B₂x₂` は、座標 `c` の成分 `γ c` を座標 `c + w (mod v)` に `κ` 倍で送る写像として
一般化する（`w = 0` の場合の `(ω-1) α_1^r x_1` も含む）。

区間の長さが `b_j = k + [u_j + w ≥ v]`（`j < S`、`u_{j+1} = (u_j + w) mod v`）のとき、解空間の次元は
`u_S + l - (b_S + 1) v`（`l = kv + w`、自然数の引き算）以下である（`count72`）。

証明は論文どおり：前向きに「区間 `j` の入力は先頭 `u_j` 座標にしかない」、後ろ向きに「最後の区間が零なら
全区間が零」を座標ごとの Vandermonde 系（`Local72`）で示し、最後の区間の空間の次元を座標ごとに数える。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable (k v w : ℕ)

/- 指標：成分 `i ≤ k` と座標 `c < v`、または末尾の `w` 座標。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Idx := (Fin (k + 1) × Fin v) ⊕ Fin w

variable {k v w}

/- 指標の座標。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def crd (hw : w < v) : Idx k v w → Fin v
  | Sum.inl ic => ic.2
  | Sum.inr c' => ⟨v - w + c', by omega⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem crd_inl (hw : w < v) (ic : Fin (k + 1) × Fin v) :
    crd hw (Sum.inl ic : Idx k v w) = ic.2 := rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem crd_inr_val (hw : w < v) (c' : Fin w) :
    ((crd hw (Sum.inr c' : Idx k v w) : Fin v) : ℕ) = v - w + c' := rfl

/- 節点。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def nd (α : Fin (k + 1) → ℂ) (αs : ℂ) : Idx k v w → ℂ
  | Sum.inl ic => α ic.1
  | Sum.inr _ => αs

/- `A_i = N D₀^i` の行。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Arow (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (i : ℕ) (c : Fin v) :
    Idx k v w → ℂ :=
  fun a => if crd hw a = c then nd α αs a ^ i else 0

/- 巡回 `c ↦ c + w`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def rot (hw : w < v) : Equiv.Perm (Fin v) :=
  haveI : NeZero v := ⟨by omega⟩
  Equiv.addRight (⟨w, hw⟩ : Fin v)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rot_val (hw : w < v) (c : Fin v) : ((rot hw c : Fin v) : ℕ) = (c + w) % v := by
  have : NeZero v := ⟨by omega⟩
  simp [rot, Fin.val_add]

/- η = 0 での出力の行。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Orow (hw : w < v) (γ : Fin v → Fin (k + 1)) (κ : ℕ → Fin v → ℂ) (j : ℕ)
    (t : Fin v) : Idx k v w → ℂ :=
  fun a => if a = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) then κ j t else 0

/- 座標 `c` の上の指標。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Fib (hw : w < v) (c : Fin v) := {a : Idx k v w // crd hw a = c}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_Arow (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (i : ℕ) (c : Fin v)
    (ξ : Idx k v w → ℂ) :
    ∑ a, ξ a * Arow hw α αs i c a =
      vrow (fun x : Fib hw c => nd α αs x.1) i ⬝ᵥ (fun x : Fib hw c => ξ x.1) := by
  classical
  simp only [Arow, mul_ite, mul_zero, dotProduct, vrow]
  rw [← Finset.sum_filter, Finset.sum_subtype (univ.filter fun a => crd hw a = c)
    (p := fun a => crd hw a = c) (by simp)]
  exact sum_congr rfl (fun x _ => mul_comm _ _)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_Orow (hw : w < v) (γ : Fin v → Fin (k + 1)) (κ : ℕ → Fin v → ℂ) (j : ℕ)
    (t : Fin v) (ξ : Idx k v w → ℂ) :
    ∑ a, ξ a * Orow hw γ κ j t a =
      κ j t * ξ (Sum.inl (γ ((rot hw).symm t), (rot hw).symm t)) := by
  classical
  simp only [Orow, mul_ite, mul_zero]
  rw [sum_ite_eq']; simp [mul_comm]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem card_Fib (hw : w < v) (c : Fin v) :
    Fintype.card (Fib (k := k) hw c) = k + 1 + if v - w ≤ (c : ℕ) then 1 else 0 := by
  classical
  rw [Fintype.card_subtype]
  have himg : ((univ : Finset (Fin (k + 1))).image (fun i => (Sum.inl (i, c) : Idx k v w))).card
      = k + 1 := by
    rw [card_image_of_injective _ (fun i j h => by simpa using h), card_univ, Fintype.card_fin]
  by_cases h : v - w ≤ (c : ℕ)
  · have : univ.filter (fun a : Idx k v w => crd hw a = c) =
        insert (Sum.inr ⟨(c : ℕ) - (v - w), by omega⟩)
          ((univ : Finset (Fin (k + 1))).image (fun i => (Sum.inl (i, c) : Idx k v w))) := by
      ext a
      rcases a with ⟨i, c''⟩ | c'
      · simp only [mem_filter, mem_univ, true_and, crd_inl, mem_insert, mem_image]
        constructor
        · rintro rfl; exact Or.inr ⟨i, rfl⟩
        · rintro (e | ⟨j, e⟩)
          · cases e
          · simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact e.2.symm
      · simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, Fin.ext_iff,
          crd_inr_val, Sum.inr.injEq]
        constructor
        · intro e; left; omega
        · rintro (e | ⟨j, e⟩)
          · omega
          · cases e
    rw [this, card_insert_of_notMem (by simp), himg, if_pos h]
  · have : univ.filter (fun a : Idx k v w => crd hw a = c) =
        (univ : Finset (Fin (k + 1))).image (fun i => (Sum.inl (i, c) : Idx k v w)) := by
      ext a
      rcases a with ⟨i, c''⟩ | c'
      · simp only [mem_filter, mem_univ, true_and, crd_inl, mem_image]
        constructor
        · rintro rfl; exact ⟨i, rfl⟩
        · rintro ⟨j, e⟩
          simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact e.2.symm
      · simp only [mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff, crd_inr_val]
        constructor
        · intro e; omega
        · rintro ⟨j, e⟩; cases e
    rw [this, himg, if_neg h]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nd_injective (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α) (αs : ℂ)
    (hαs : ∀ i, α i ≠ αs) (c : Fin v) :
    Function.Injective (fun x : Fib (k := k) hw c => nd α αs x.1) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  simp only at hxy
  apply Subtype.ext
  rcases x with ⟨i, cx⟩ | x' <;> rcases y with ⟨i', cy⟩ | y'
  · simp only [nd] at hxy
    simp only [crd_inl] at hx hy
    simp only [Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨hα hxy, hx.trans hy.symm⟩
  · exact absurd hxy (hαs i)
  · exact absurd hxy.symm (hαs i')
  · have h1 := congrArg Fin.val hx; have h2 := congrArg Fin.val hy
    rw [crd_inr_val] at h1 h2
    simp only [Sum.inr.injEq]
    exact Fin.ext (by omega)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nd_ne_zero (α : Fin (k + 1) → ℂ) (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs0 : αs ≠ 0)
    (a : Idx k v w) : nd α αs a ≠ 0 := by
  rcases a with ⟨i, c⟩ | c' <;> simp [nd, hα0, hαs0]

end RectangularH3.DuetU2

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

/-! ### 数え上げの算術 -/

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_range_ge (v a : ℕ) :
    ∑ c ∈ range v, (if a ≤ c then 1 else 0) = v - a := by
  rw [sum_boole, show (range v).filter (fun c => a ≤ c) = Ico a v by
    ext c; simp only [mem_filter, mem_range, mem_Ico]; omega]
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_range_lt (v u : ℕ) (hu : u ≤ v) :
    ∑ c ∈ range v, (if u ≤ c then 0 else 1) = u := by
  have : ∀ c, (if u ≤ c then 0 else 1) = if c < u then 1 else 0 := by
    intro c; split_ifs <;> omega
  simp only [this]
  rw [sum_boole, show (range v).filter (fun c => c < u) = range u by
    ext c; simp only [mem_filter, mem_range]; omega]
  simp

/- 最後の区間の座標ごとの次元の合計。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum72_bound (k v w u b : ℕ) (hw : w < v) (hu : u < v) :
    ∑ c : Fin v, (k + 1 + (if v - w ≤ (c : ℕ) then 1 else 0) -
        (b + 1 - (if u ≤ (c : ℕ) then 0 else 1) + 1)) ≤ u + (k * v + w) - (b + 1) * v := by
  rw [Fin.sum_univ_eq_sum_range (fun c => k + 1 + (if v - w ≤ c then 1 else 0) -
    (b + 1 - (if u ≤ c then 0 else 1) + 1)) v]
  rcases Nat.lt_or_ge b k with hbk | hbk
  · -- 切り捨てなし
    have hterm : ∀ c, k + 1 + (if v - w ≤ c then 1 else 0) - (b + 1 - (if u ≤ c then 0 else 1) + 1)
        = (k - b - 1) + (if v - w ≤ c then 1 else 0) + (if u ≤ c then 0 else 1) := by
      intro c; split_ifs <;> omega
    simp only [hterm]
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_ge,
      sum_range_lt v u hu.le]
    have h1 : (k - b - 1) * v = k * v - (b + 1) * v := by
      rw [Nat.sub_sub, Nat.sub_mul]
    have h2 : (b + 1) * v ≤ k * v := Nat.mul_le_mul_right v (by omega)
    rw [mul_comm v, h1]
    omega
  · rcases Nat.eq_or_lt_of_le hbk with hbk' | hbk'
    · subst hbk'
      have hterm : ∀ c, k + 1 + (if v - w ≤ c then 1 else 0) - (k + 1 - (if u ≤ c then 0 else 1) + 1)
          = if v - w ≤ c ∧ c < u then 1 else 0 := by
        intro c; split_ifs <;> omega
      simp only [hterm]
      rw [sum_boole, show (range v).filter (fun c => v - w ≤ c ∧ c < u) = Ico (v - w) u by
        ext c; simp only [mem_filter, mem_range, mem_Ico]; omega]
      simp only [Nat.card_Ico, Nat.cast_id]
      have : (k + 1) * v = k * v + v := by ring
      omega
    · have hterm : ∀ c, k + 1 + (if v - w ≤ c then 1 else 0) - (b + 1 - (if u ≤ c then 0 else 1) + 1)
          = 0 := by
        intro c; split_ifs <;> omega
      simp only [hterm, sum_const_zero]
      exact Nat.zero_le _

end RectangularH3.DuetU2
end

/- DuetU2.Main72 -/
section
/-!
# 第8.43節：η = 0 の連立系 (72) の次元の上界（`count72`）

前向き（`fwd`）：区間 `j` の入力 `N Z_j` は先頭 `u_j` 座標にしかない。
後ろ向き（`bwd`）：最後の区間が零なら全区間が零（各区間の出力が零なら、入力の台の条件と
座標ごとの Vandermonde 系から区間全体が零）。
従って解は最後の区間の値で決まり、その空間の次元を座標ごとに数えると `u_S + l - (b_S + 1) v` 以下。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable {k v w : ℕ}

section Local

variable (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
  (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)

include hα hα0 hαs hαs0 in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fib_zero (c : Fin v) (ξ : Idx k v w → ℂ) (i0 r : ℕ)
    (hr : Fintype.card (Fib (k := k) hw c) ≤ r)
    (h : ∀ i, i0 ≤ i → i < i0 + r → ∑ a, ξ a * Arow hw α αs i c a = 0) :
    ∀ x : Fib hw c, ξ x.1 = 0 := by
  have := vrow_zero (fun x : Fib (k := k) hw c => nd α αs x.1) (nd_injective hw α hα αs hαs c)
    (fun x => nd_ne_zero α hα0 αs hαs0 x.1) i0 r hr (fun x : Fib hw c => ξ x.1)
    (fun i h1 h2 => by rw [← sum_Arow]; exact h i h1 h2)
  exact fun x => congrFun this x

include hα hα0 hαs hαs0 in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fib_zero_unit (γ : Fin v → Fin (k + 1)) (c : Fin v) (ξ : Idx k v w → ℂ) (i0 r : ℕ)
    (hr : Fintype.card (Fib (k := k) hw c) ≤ r + 1) (hγ : ξ (Sum.inl (γ c, c)) = 0)
    (h : ∀ i, i0 ≤ i → i < i0 + r → ∑ a, ξ a * Arow hw α αs i c a = 0) :
    ∀ x : Fib hw c, ξ x.1 = 0 := by
  have := vrow_zero_unit (fun x : Fib (k := k) hw c => nd α αs x.1)
    (nd_injective hw α hα αs hαs c) (fun x => nd_ne_zero α hα0 αs hαs0 x.1) i0 r
    ⟨Sum.inl (γ c, c), rfl⟩ hr (fun x : Fib hw c => ξ x.1) hγ
    (fun i h1 h2 => by rw [← sum_Arow]; exact h i h1 h2)
  exact fun x => congrFun this x

end Local

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mod_tail {v w c : ℕ} (hw : w < v) (hc : c < v) (h : v - w ≤ c) : (c + w) % v = c + w - v := by
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mod_head {v w c : ℕ} (h : c + w < v) : (c + w) % v = c + w := Nat.mod_eq_of_lt h

/- **第8.41〜8.43節：η = 0 の連立系 (72) の次元。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem count72 (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)
    (γ : Fin v → Fin (k + 1)) (κ : ℕ → Fin v → ℂ) (hκ : ∀ j t, κ j t ≠ 0)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) :
    finrank ℂ (Sol72 S (Arow hw α αs) (Orow hw γ κ) b) ≤ u S + (k * v + w) - (b S + 1) * v := by
  classical
  have hv : 0 < v := by omega
  have hult : ∀ j, u j < v := by
    intro j; cases j with
    | zero => rw [hu0]; omega
    | succ j => rw [hus]; exact Nat.mod_lt _ hv
  have hcard := card_Fib (k := k) hw
  set Sol := Sol72 S (Arow hw α αs) (Orow hw γ κ) b with hSol
  -- 前向き
  have fwd : ∀ Z ∈ Sol, ∀ j (hj : j ≤ S) (c : Fin v), u j ≤ c →
      ∑ a, Z (⟨j, by omega⟩, a) * Arow hw α αs 0 c a = 0 := by
    intro Z hZ j
    induction j with
    | zero => intro _ c _; exact sol72_init hZ c
    | succ j ih =>
      intro hj t ht
      have hlink := sol72_link hZ ⟨j, by omega⟩ t
      have e1 : (⟨j, by omega⟩ : Fin S).succ = (⟨j + 1, by omega⟩ : Fin (S + 1)) := rfl
      have e2 : Fin.castSucc (⟨j, by omega⟩ : Fin S) = (⟨j, by omega⟩ : Fin (S + 1)) := rfl
      rw [e1, e2, sum_Orow] at hlink
      rw [hlink]
      set c := (rot hw).symm t with hcdef
      have htc : t = rot hw c := ((rot hw).apply_symm_apply t).symm
      have hval := rot_val hw c
      rw [htc, hval] at ht
      suffices hz : ∀ x : Fib (k := k) hw c, Z (⟨j, by omega⟩, x.1) = 0 by
        rw [hz ⟨Sum.inl (γ c, c), rfl⟩, mul_zero]
      have hmid : ∀ i, 1 ≤ i → i ≤ b j →
          ∑ a, Z (⟨j, by omega⟩, a) * Arow hw α αs i c a = 0 :=
        fun i h1 h2 => sol72_mid hZ ⟨j, by omega⟩ i h1 h2 c
      have hbj := hb j (by omega)
      have hus' := hus j
      have hcv := c.2
      have hujv := hult j
      by_cases hcar : v ≤ u j + w
      · rw [if_pos hcar] at hbj
        by_cases htail : v - w ≤ (c : ℕ)
        · have huc : u j ≤ (c : ℕ) := by
            rw [mod_tail hw hcv htail] at ht
            rw [hus', mod_tail hw hujv (by omega)] at ht
            omega
          exact fib_zero hw α hα hα0 αs hαs hαs0 c _ 0 (k + 2)
            (by rw [hcard, if_pos htail]) (fun i _ hi => by
              rcases Nat.eq_zero_or_pos i with h0 | h0
              · subst h0; exact ih (by omega) c huc
              · exact hmid i h0 (by omega))
        · exact fib_zero hw α hα hα0 αs hαs hαs0 c _ 1 (k + 1)
            (by rw [hcard, if_neg htail]) (fun i h1 hi => hmid i h1 (by omega))
      · rw [if_neg hcar] at hbj
        by_cases htail : v - w ≤ (c : ℕ)
        · exfalso
          rw [mod_tail hw hcv htail, hus', mod_head (by omega)] at ht
          omega
        · have huc : u j ≤ (c : ℕ) := by
            rw [mod_head (by omega), hus', mod_head (by omega)] at ht
            omega
          exact fib_zero hw α hα hα0 αs hαs hαs0 c _ 0 (k + 1)
            (by rw [hcard, if_neg htail]) (fun i _ hi => by
              rcases Nat.eq_zero_or_pos i with h0 | h0
              · subst h0; exact ih (by omega) c huc
              · exact hmid i h0 (by omega))
  -- 後ろ向き
  have bwd : ∀ Z ∈ Sol, (∀ a, Z (Fin.last S, a) = 0) →
      ∀ m (hm : m ≤ S) a, Z (⟨S - m, by omega⟩, a) = 0 := by
    intro Z hZ hlast m
    induction m with
    | zero => intro _ a; exact hlast a
    | succ m ih =>
      intro hm a
      have hz1 : ∀ a, Z (⟨S - (m + 1) + 1, by omega⟩, a) = 0 := by
        intro a
        have h := ih (by omega) a
        have hfin : (⟨S - m, by omega⟩ : Fin (S + 1)) = ⟨S - (m + 1) + 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        rw [hfin] at h; exact h
      set j := S - (m + 1) with hjdef
      have hout : ∀ c : Fin v, Z (⟨j, by omega⟩, Sum.inl (γ c, c)) = 0 := by
        intro c
        have hlink := sol72_link hZ ⟨j, by omega⟩ (rot hw c)
        have e1 : (⟨j, by omega⟩ : Fin S).succ = (⟨j + 1, by omega⟩ : Fin (S + 1)) := rfl
        have e2 : Fin.castSucc (⟨j, by omega⟩ : Fin S) = (⟨j, by omega⟩ : Fin (S + 1)) := rfl
        rw [e1, e2, sum_Orow, Equiv.symm_apply_apply] at hlink
        rw [sum_eq_zero (fun a _ => by rw [hz1 a, zero_mul])] at hlink
        exact (mul_eq_zero.mp hlink.symm).resolve_left (hκ _ _)
      have hbj := hb j (by omega)
      have hujv := hult j
      have key : ∀ c : Fin v, ∀ x : Fib (k := k) hw c, Z (⟨j, by omega⟩, x.1) = 0 := by
        intro c
        have hmid : ∀ i, 1 ≤ i → i ≤ b j →
            ∑ a, Z (⟨j, by omega⟩, a) * Arow hw α αs i c a = 0 :=
          fun i h1 h2 => sol72_mid hZ ⟨j, by omega⟩ i h1 h2 c
        have hcv := c.2
        by_cases hcar : v ≤ u j + w
        · rw [if_pos hcar] at hbj
          by_cases htail : v - w ≤ (c : ℕ)
          · exact fib_zero_unit hw α hα hα0 αs hαs hαs0 γ c _ 1 (k + 1)
              (by rw [hcard, if_pos htail]) (hout c) (fun i h1 hi => hmid i h1 (by omega))
          · exact fib_zero hw α hα hα0 αs hαs hαs0 c _ 1 (k + 1)
              (by rw [hcard, if_neg htail]) (fun i h1 hi => hmid i h1 (by omega))
        · rw [if_neg hcar] at hbj
          by_cases htail : v - w ≤ (c : ℕ)
          · exact fib_zero_unit hw α hα hα0 αs hαs hαs0 γ c _ 0 (k + 1)
              (by rw [hcard, if_pos htail]) (hout c) (fun i _ hi => by
                rcases Nat.eq_zero_or_pos i with h0 | h0
                · subst h0; exact fwd Z hZ j (by omega) c (by omega)
                · exact hmid i h0 (by omega))
          · exact fib_zero_unit hw α hα hα0 αs hαs hαs0 γ c _ 1 k
              (by rw [hcard, if_neg htail]) (hout c) (fun i h1 hi => hmid i h1 (by omega))
      exact key (crd hw a) ⟨a, rfl⟩
  -- 最後の区間の空間
  set FR : Set (Idx k v w → ℂ) :=
    {r | ∃ c : Fin v, u S ≤ (c : ℕ) ∧ r = Arow hw α αs 0 c} ∪
    {r | ∃ (i : ℕ) (c : Fin v), 1 ≤ i ∧ i ≤ b S ∧ r = Arow hw α αs i c} ∪
    {r | ∃ t, r = Orow hw γ κ S t} with hFR
  have hmap : ∀ Z ∈ Sol, (fun a => Z (Fin.last S, a)) ∈ ann FR := by
    intro Z hZ r hr
    rcases hr with (⟨c, hc, rfl⟩ | ⟨i, c, h1, h2, rfl⟩) | ⟨t, rfl⟩
    · rw [dotProduct]; exact fwd Z hZ S le_rfl c hc
    · rw [dotProduct]; exact sol72_mid hZ (Fin.last S) i h1 h2 c
    · rw [dotProduct]; exact sol72_last hZ t
  let φ : Sol →ₗ[ℂ] ann FR :=
    { toFun := fun Z => ⟨fun a => Z.1 (Fin.last S, a), hmap Z.1 Z.2⟩
      map_add' := fun Z1 Z2 => by ext a; rfl
      map_smul' := fun c Z => by ext a; rfl }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ0
    have hlast : ∀ a, Z.1 (Fin.last S, a) = 0 := fun a => congrFun (congrArg Subtype.val hZ0) a
    ext ⟨j, a⟩
    have := bwd Z.1 Z.2 hlast (S - j) (by omega) a
    have hfin : (⟨S - (S - (j : ℕ)), by omega⟩ : Fin (S + 1)) = j := Fin.ext (by simp only; omega)
    rw [hfin] at this
    exact this
  have h1 : finrank ℂ Sol ≤ finrank ℂ (ann FR) := LinearMap.finrank_le_finrank_of_injective hφ
  -- 座標ごとに分ける
  set i0 : Fin v → ℕ := fun c => if u S ≤ (c : ℕ) then 0 else 1 with hi0
  set LR : (c : Fin v) → Set (Fib (k := k) hw c → ℂ) := fun c =>
    {r | ∃ i, i0 c ≤ i ∧ i ≤ b S ∧ r = vrow (fun x : Fib (k := k) hw c => nd α αs x.1) i} ∪
      {Pi.single (⟨Sum.inl (γ c, c), rfl⟩ : Fib (k := k) hw c) 1} with hLR
  have hloc : ∀ ξ ∈ ann FR, ∀ c, (fun x : Fib (k := k) hw c => ξ x.1) ∈ ann (LR c) := by
    intro ξ hξ c r hr
    rcases hr with ⟨i, hi1, hi2, rfl⟩ | hr
    · rw [dotProduct_comm, ← sum_Arow]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        have hc : u S ≤ (c : ℕ) := by
          by_contra h; simp only [hi0, if_neg h] at hi1; omega
        have := hξ _ (Or.inl (Or.inl ⟨c, hc, rfl⟩))
        rwa [dotProduct] at this
      · have := hξ _ (Or.inl (Or.inr ⟨i, c, h0, hi2, rfl⟩))
        rwa [dotProduct] at this
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      have := hξ _ (Or.inr ⟨rot hw c, rfl⟩)
      rw [dotProduct, sum_Orow, Equiv.symm_apply_apply] at this
      have hz := (mul_eq_zero.mp this).resolve_left (hκ _ _)
      rw [dotProduct_single, mul_one]
      exact hz
  let ψ : ann FR →ₗ[ℂ] ((c : Fin v) → ann (LR c)) :=
    { toFun := fun ξ c => ⟨fun x => ξ.1 x.1, hloc ξ.1 ξ.2 c⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ0
    ext a
    have := congrArg (fun f => (f (crd hw a)).1 ⟨a, rfl⟩) hξ0
    exact this
  have h2 : finrank ℂ (ann FR) ≤ ∑ c, finrank ℂ (ann (LR c)) := by
    have := LinearMap.finrank_le_finrank_of_injective hψ
    rwa [Module.finrank_pi_fintype] at this
  -- 各座標の次元
  have h3 : ∀ c : Fin v, finrank ℂ (ann (LR c)) ≤
      Fintype.card (Fib (k := k) hw c) - (b S + 1 - i0 c + 1) := by
    intro c
    set m := Fintype.card (Fib (k := k) hw c)
    set e := b S + 1 - i0 c with he
    have hi0le : i0 c ≤ 1 := by simp only [hi0]; split_ifs <;> omega
    by_cases hem : m ≤ e
    · -- 解は零
      have hbot : ann (LR c) = ⊥ := by
        rw [eq_bot_iff]
        intro ξ hξ
        rw [Submodule.mem_bot]
        exact vrow_zero (fun x : Fib (k := k) hw c => nd α αs x.1) (nd_injective hw α hα αs hαs c)
          (fun x => nd_ne_zero α hα0 αs hαs0 x.1) (i0 c) m le_rfl ξ (fun i h1 h2 => by
            have := hξ (vrow _ i) (Or.inl ⟨i, h1, by omega, rfl⟩)
            rwa [dotProduct_comm] at this)
      rw [hbot, finrank_bot]; exact Nat.zero_le _
    · push Not at hem
      have hli := vrow_unit_li (fun x : Fib (k := k) hw c => nd α αs x.1)
        (nd_injective hw α hα αs hαs c) (fun x => nd_ne_zero α hα0 αs hαs0 x.1) (i0 c) e
        ⟨Sum.inl (γ c, c), rfl⟩ hem
      have hsub : Set.range (Option.elim' (Pi.single (⟨Sum.inl (γ c, c), rfl⟩ : Fib (k := k) hw c)
          (1 : ℂ)) (fun j : Fin e => vrow (fun x : Fib (k := k) hw c => nd α αs x.1) (i0 c + j)))
          ⊆ LR c := by
        rintro _ ⟨o, rfl⟩
        rcases o with _ | j
        · exact Or.inr rfl
        · exact Or.inl ⟨i0 c + j, by omega, by have := j.2; omega, rfl⟩
      have hspan : e + 1 ≤ finrank ℂ (span ℂ (LR c)) := by
        have := Submodule.finrank_mono (R := ℂ) (span_mono (R := ℂ) hsub)
        rw [finrank_span_eq_card hli, Fintype.card_option, Fintype.card_fin] at this
        exact this
      exact finrank_ann_le (LR c) (e + 1) hspan
  calc finrank ℂ Sol ≤ finrank ℂ (ann FR) := h1
    _ ≤ ∑ c, finrank ℂ (ann (LR c)) := h2
    _ ≤ ∑ c : Fin v, (k + 1 + (if v - w ≤ (c : ℕ) then 1 else 0) -
          (b S + 1 - (if u S ≤ (c : ℕ) then 0 else 1) + 1)) := by
        refine sum_le_sum (fun c _ => ?_)
        have := h3 c
        rwa [hcard c] at this
    _ ≤ u S + (k * v + w) - (b S + 1) * v := sum72_bound k v w (u S) (b S) hw (hult S)

end RectangularH3.DuetU2
end

/- DuetU2.Conc72 -/
section
/-!
# 第8.41節：実際の行列 `T = Δ + η⁻¹ B` での (72) の次元

`T` は各指標 `a` に対角成分 `Δ a` を持ち、辺 `c → c + w` の色 `γ c` の成分で
`e_{(γ c, c)} ↦ η⁻¹ e_{(γ c, c + w)}` を足した行列。出力の行は `N T D₀^{b_j}`。
`η → 0` の極限（`η N T D₀^b → C₀`）と半連続性で、有限個を除く `η ≠ 0` について
解空間の次元は `count72` の評価以下（`conc72_bound`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix Polynomial

variable {k v w : ℕ}

/- 辺の行き先の指標：座標 `t` に入る辺の始点 `(γ c, c)`、`c = t - w`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def edgeSrc (hw : w < v) (γ : Fin v → Fin (k + 1)) (t : Fin v) : Idx k v w :=
  Sum.inl (γ ((rot hw).symm t), (rot hw).symm t)

/- 出力の行 `N T D₀^{b_j}`（`T = Δ + η⁻¹ B`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def OutN (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (γ : Fin v → Fin (k + 1))
    (Δ : Idx k v w → ℂ) (η : ℂ) (b : ℕ → ℕ) (j : ℕ) (t : Fin v) : Idx k v w → ℂ :=
  fun a => ((if crd hw a = t then Δ a else 0) + (if a = edgeSrc hw γ t then η⁻¹ else 0)) *
    nd α αs a ^ b j

/- `η N T D₀^{b_j}` を `η` の多項式として。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def OutNP (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (γ : Fin v → Fin (k + 1))
    (Δ : Idx k v w → ℂ) (b : ℕ → ℕ) (j : ℕ) (t : Fin v) : Idx k v w → ℂ[X] :=
  fun a => C ((if crd hw a = t then Δ a else 0) * nd α αs a ^ b j) * X +
    C ((if a = edgeSrc hw γ t then 1 else 0) * nd α αs a ^ b j)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem OutNP_eval_zero (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (γ : Fin v → Fin (k + 1))
    (Δ : Idx k v w → ℂ) (b : ℕ → ℕ) :
    (fun j t a => (OutNP hw α αs γ Δ b j t a).eval 0) =
      Orow hw γ (fun j t => α (γ ((rot hw).symm t)) ^ b j) := by
  funext j t a
  simp only [OutNP, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, Orow]
  by_cases h : a = edgeSrc hw γ t
  · rw [if_pos h, one_mul]
    rw [if_pos (show a = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) from h), h]; rfl
  · rw [if_neg h, zero_mul]
    rw [if_neg (show ¬ a = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) from h)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem OutNP_eval (hw : w < v) (α : Fin (k + 1) → ℂ) (αs : ℂ) (γ : Fin v → Fin (k + 1))
    (Δ : Idx k v w → ℂ) (b : ℕ → ℕ) (η : ℂ) (hη : η ≠ 0) :
    (fun j t a => (OutNP hw α αs γ Δ b j t a).eval η) =
      fun j t a => η * OutN hw α αs γ Δ η b j t a := by
  funext j t a
  simp only [OutNP, OutN, eval_add, eval_mul, eval_C, eval_X]
  split_ifs <;> field_simp <;> ring

/- **実際の `T` での (72) の次元評価。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem conc72_bound (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)
    (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) (T' : Finset ℂ) :
    ∃ η, η ∉ T' ∧ η ≠ 0 ∧
      finrank ℂ (Sol72 S (Arow hw α αs) (OutN hw α αs γ Δ η b) b) ≤
        u S + (k * v + w) - (b S + 1) * v := by
  have hB : ∀ j : Fin (S + 1), b j ≤ ∑ i ∈ range (S + 1), b i := fun j =>
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_range.mpr j.2)
  obtain ⟨η, h1, h2, h3⟩ := finrank_sol72_semicont _ (Arow hw α αs) (OutNP hw α αs γ Δ b) b hB T'
  refine ⟨η, h1, h2, ?_⟩
  rw [OutNP_eval_zero, OutNP_eval hw α αs γ Δ b η h2] at h3
  rw [finrank_sol72_smul (Arow hw α αs) (OutN hw α αs γ Δ η b) b η h2] at h3
  refine h3.trans (count72 hw α hα hα0 αs hαs hαs0 γ _ (fun j t => pow_ne_zero _ (hα0 _))
    S b u hu0 hus hb)

end RectangularH3.DuetU2
end

/- DuetU2.Basis72 -/
section
/-!
# 連立系 (72)：基底の取り替え（第8.41節の固有基底）

係数を可逆行列 `M` で取り替えた系（`A' = M A`, `Out' = M Out`）の解空間は、
各区間ごとに `Z ↦ Z M` で元の系の解空間と同型（`ann(rows·E) = E⁻¹·ann(rows)`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable {ι : Type*} [Fintype ι] {S v : ℕ}

/- 係数行の取り替え `(M • r) a = Σ_b M a b * r b`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def mulRows (M : Matrix ι ι ℂ) (F : ℕ → Fin v → ι → ℂ) : ℕ → Fin v → ι → ℂ :=
  fun i c a => ∑ b', M a b' * F i c b'

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_mulRows (M : Matrix ι ι ℂ) (F : ℕ → Fin v → ι → ℂ) (z : ι → ℂ) (i : ℕ) (c : Fin v) :
    ∑ a, z a * mulRows M F i c a = ∑ b', (z ᵥ* M) b' * F i c b' := by
  simp only [mulRows, vecMul, dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/- 区間ごとの右からの掛け算。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def blkMul (M : Matrix ι ι ℂ) :
    (Fin (S + 1) × ι → ℂ) →ₗ[ℂ] (Fin (S + 1) × ι → ℂ) where
  toFun Z x := ((fun a => Z (x.1, a)) ᵥ* M) x.2
  map_add' Z W := by
    funext x
    show (((fun a => Z (x.1, a)) + (fun a => W (x.1, a))) ᵥ* M) x.2 = _
    rw [add_vecMul]; rfl
  map_smul' r Z := by
    funext x
    show ((r • fun a => Z (x.1, a)) ᵥ* M) x.2 = _
    rw [smul_vecMul]; rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem blkMul_apply (M : Matrix ι ι ℂ) (Z : Fin (S + 1) × ι → ℂ) (j : Fin (S + 1)) (a : ι) :
    blkMul (S := S) M Z (j, a) = ((fun a => Z (j, a)) ᵥ* M) a := rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem blkMul_mul (M N : Matrix ι ι ℂ) (Z : Fin (S + 1) × ι → ℂ) :
    blkMul (S := S) N (blkMul M Z) = blkMul (M * N) Z := by
  funext x; simp only [blkMul, LinearMap.coe_mk, AddHom.coe_mk, vecMul_vecMul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem blkMul_one [DecidableEq ι] (Z : Fin (S + 1) × ι → ℂ) : blkMul (S := S) (1 : Matrix ι ι ℂ) Z = Z := by
  funext x; simp [blkMul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mem_sol72_mulRows (M : Matrix ι ι ℂ) (A Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ)
    (Z : Fin (S + 1) × ι → ℂ) :
    Z ∈ Sol72 S (mulRows M A) (mulRows M Out) b ↔ blkMul M Z ∈ Sol72 S A Out b := by
  rw [mem_sol72_iff, mem_sol72_iff]
  simp only [sum_mulRows, blkMul_apply]

/- **基底の取り替えで次元は不変。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_sol72_mulRows [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : IsUnit M.det)
    (A Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    finrank ℂ (Sol72 S (mulRows M A) (mulRows M Out) b) = finrank ℂ (Sol72 S A Out b) := by
  have hinv : M * M⁻¹ = 1 := mul_nonsing_inv M hM
  have hinv' : M⁻¹ * M = 1 := nonsing_inv_mul M hM
  let Φ : (Fin (S + 1) × ι → ℂ) ≃ₗ[ℂ] (Fin (S + 1) × ι → ℂ) :=
    { blkMul M with
      invFun := blkMul M⁻¹
      left_inv := fun Z => by
        show blkMul M⁻¹ (blkMul M Z) = Z
        rw [blkMul_mul, hinv, blkMul_one]
      right_inv := fun Z => by
        show blkMul M (blkMul M⁻¹ Z) = Z
        rw [blkMul_mul, hinv', blkMul_one] }
  have hmap : (Sol72 S (mulRows M A) (mulRows M Out) b).map Φ.toLinearMap = Sol72 S A Out b := by
    ext W
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact (mem_sol72_mulRows M A Out b Z).mp hZ
    · intro hW
      refine ⟨Φ.symm W, ?_, by simp⟩
      show Φ.symm W ∈ Sol72 S (mulRows M A) (mulRows M Out) b
      rw [mem_sol72_mulRows]
      have : blkMul M (Φ.symm W) = W := Φ.apply_symm_apply W
      rw [this]; exact hW
  rw [← hmap, LinearEquiv.finrank_map_eq]

end RectangularH3.DuetU2
end

/- DuetU2.Eigen72 -/
section
/-!
# 第8.41節：`T = Δ + η⁻¹ B` の固有基底

`B` は部分関数 `sc`（辺 `a → sc a`）で与え、三本続く辺はなく（`sc³ = none`）、
道の上の対角成分は相異なるとする。固有ベクトル
`f_a = e_a + c₁ e_{sc a} + c₂ e_{sc² a}`、`c₁ = η⁻¹/(Δ_a - Δ_{sc a})`、`c₂ = c₁ η⁻¹/(Δ_a - Δ_{sc² a})`
を並べた行列 `E` について `T E = E Δ`（`TE_eq`）、`det E = 1`（`det_Em`）。
-/

namespace RectangularH3.DuetU2

open Finset Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- `T = Δ + η⁻¹ B`（列 `a` は `Δ_a e_a + η⁻¹ e_{sc a}`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Tm (sc : ι → Option ι) (Δ : ι → ℂ) (η : ℂ) : Matrix ι ι ℂ :=
  fun a' a => (if a' = a then Δ a else 0) + (if sc a = some a' then η⁻¹ else 0)

/- 二つ先。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def sc2 (sc : ι → Option ι) (a : ι) : Option ι := (sc a).bind sc

/- 係数 `c₁`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def cf1 (sc : ι → Option ι) (Δ : ι → ℂ) (η : ℂ) (a : ι) : ℂ :=
  (sc a).elim 0 (fun b => η⁻¹ / (Δ a - Δ b))

/- 係数 `c₂`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def cf2 (sc : ι → Option ι) (Δ : ι → ℂ) (η : ℂ) (a : ι) : ℂ :=
  (sc2 sc a).elim 0 (fun c => cf1 sc Δ η a * η⁻¹ / (Δ a - Δ c))

/- 固有ベクトルを並べた行列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Em (sc : ι → Option ι) (Δ : ι → ℂ) (η : ℂ) : Matrix ι ι ℂ :=
  fun b a => (if b = a then 1 else 0) + (if sc a = some b then cf1 sc Δ η a else 0) +
    (if sc2 sc a = some b then cf2 sc Δ η a else 0)

/- 道の条件。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure PathCond (sc : ι → Option ι) (Δ : ι → ℂ) : Prop where
  three : ∀ a b c, sc a = some b → sc b = some c → sc c = none
  ne1 : ∀ a b, sc a = some b → Δ a ≠ Δ b
  ne2 : ∀ a b c, sc a = some b → sc b = some c → Δ a ≠ Δ c

variable {sc : ι → Option ι} {Δ : ι → ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_sc_mul (f : ι → ℂ) (a' : ι) :
    ∑ b, (if sc b = some a' then (1 : ℂ) else 0) * f b =
      ∑ b ∈ univ.filter (fun b => sc b = some a'), f b := by
  rw [sum_filter]; exact sum_congr rfl (fun b _ => by split_ifs <;> simp)

/- `(T E)_{a',a} = Δ_{a'} E_{a',a} + η⁻¹ Σ_{sc b = a'} E_{b,a}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem TE_apply (η : ℂ) (a' a : ι) :
    (Tm sc Δ η * Em sc Δ η) a' a =
      Δ a' * Em sc Δ η a' a + η⁻¹ * ∑ b, Em sc Δ η b a * (if sc b = some a' then 1 else 0) := by
  simp only [mul_apply, Tm, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    if_true, mul_sum]
  congr 1
  exact sum_congr rfl (fun b _ => by split_ifs <;> simp [mul_comm])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem TE_eq (hP : PathCond sc Δ) (η : ℂ) :
    Tm sc Δ η * Em sc Δ η = Em sc Δ η * diagonal Δ := by
  ext a' a
  rw [TE_apply, mul_diagonal]
  rcases h1 : sc a with _ | b
  · have hE : ∀ x, Em sc Δ η x a = if x = a then 1 else 0 := fun x => by
      simp [Em, h1, sc2]
    simp only [hE, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, h1, reduceCtorEq,
      if_false, mul_zero, add_zero]
    split_ifs with h <;> simp [h]
  · rcases h2 : sc b with _ | c
    · have hab : a ≠ b := fun h => hP.ne1 a b h1 (by rw [h])
      have hE : ∀ x, Em sc Δ η x a = (if x = a then 1 else 0) +
          (if x = b then η⁻¹ / (Δ a - Δ b) else 0) := fun x => by
        simp only [Em, sc2, cf1, cf2, h1, h2, Option.bind_some, Option.elim_some, Option.elim_none,
          Option.some.injEq, reduceCtorEq, if_false, add_zero, @eq_comm _ b x]
      simp only [hE, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
        if_true, h1, h2, reduceCtorEq, if_false, mul_zero, add_zero, Option.some.injEq]
      have hD : Δ a - Δ b ≠ 0 := sub_ne_zero.mpr (hP.ne1 a b h1)
      by_cases ha : a' = a
      · subst ha; simp [hab, Ne.symm hab]
      · by_cases hb : a' = b
        · subst hb; simp only [ha, if_false, if_true, zero_add]; field_simp; ring
        · simp [ha, hb, Ne.symm hb]
    · have h3 : sc c = none := hP.three a b c h1 h2
      have hab : a ≠ b := fun h => hP.ne1 a b h1 (by rw [h])
      have hbc : b ≠ c := fun h => hP.ne1 b c h2 (by rw [h])
      have hac : a ≠ c := fun h => hP.ne2 a b c h1 h2 (by rw [h])
      have hE : ∀ x, Em sc Δ η x a = (if x = a then 1 else 0) +
          (if x = b then η⁻¹ / (Δ a - Δ b) else 0) +
          (if x = c then η⁻¹ / (Δ a - Δ b) * η⁻¹ / (Δ a - Δ c) else 0) := fun x => by
        simp only [Em, sc2, cf1, cf2, h1, h2, Option.bind_some, Option.elim_some,
          Option.some.injEq, @eq_comm _ b x, @eq_comm _ c x]
      simp only [hE, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
        if_true, h1, h2, h3, reduceCtorEq, if_false, mul_zero, add_zero, Option.some.injEq]
      have hD1 : Δ a - Δ b ≠ 0 := sub_ne_zero.mpr (hP.ne1 a b h1)
      have hD2 : Δ a - Δ c ≠ 0 := sub_ne_zero.mpr (hP.ne2 a b c h1 h2)
      by_cases ha : a' = a
      · subst ha; simp [hab, hac, Ne.symm hab, Ne.symm hac]
      · by_cases hb : a' = b
        · subst hb; simp only [ha, hbc, Ne.symm hbc, if_false, if_true, zero_add, add_zero]
          field_simp; ring
        · by_cases hc : a' = c
          · subst hc
            simp only [ha, hb, hbc, Ne.symm hbc, if_false, if_true, zero_add, add_zero]
            field_simp; ring
          · simp [ha, hb, hc, Ne.symm hb, Ne.symm hc]

/- 残りの段数（`sc` で減る）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def remS (sc : ι → Option ι) (a : ι) : ℕ :=
  match sc a with
  | none => 0
  | some b => match sc b with
    | none => 1
    | some _ => 2

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem remS_sc (hP : PathCond sc Δ) {a b : ι} (h : sc a = some b) : remS sc b < remS sc a := by
  unfold remS
  rcases h2 : sc b with _ | c
  · simp [h, h2]
  · simp [h, h2, hP.three a b c h h2]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem det_Em (hP : PathCond sc Δ) (η : ℂ) : (Em sc Δ η).det = 1 := by
  have hbt : BlockTriangular (Em sc Δ η) (remS sc) := by
    intro x a hlt
    simp only [Em]
    have hxa : x ≠ a := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have h1 : sc a ≠ some x := fun h => by
      have := remS_sc hP h; omega
    have h2 : sc2 sc a ≠ some x := fun h => by
      unfold sc2 at h
      rcases hb : sc a with _ | b
      · rw [hb] at h; simp at h
      · rw [hb, Option.bind_some] at h
        have := remS_sc hP hb; have := remS_sc hP h; omega
    simp [hxa, h1, h2]
  rw [hbt.det]
  refine prod_eq_one (fun r _ => ?_)
  have : (Em sc Δ η).toSquareBlock (remS sc) r = 1 := by
    ext x y
    rw [toSquareBlock_def, of_apply, one_apply]
    simp only [Em]
    have h1 : sc y.1 ≠ some x.1 := fun h => by
      have := remS_sc hP h; rw [x.2, y.2] at this; exact lt_irrefl _ this
    have h2 : sc2 sc y.1 ≠ some x.1 := fun h => by
      unfold sc2 at h
      rcases hb : sc y.1 with _ | b
      · rw [hb] at h; simp at h
      · rw [hb, Option.bind_some] at h
        have := remS_sc hP hb; have := remS_sc hP h; rw [x.2, y.2] at *; omega
    simp only [h1, h2, if_false, add_zero, Subtype.ext_iff]
  rw [this, det_one]

end RectangularH3.DuetU2
end

/- DuetU2.EigenConc72 -/
section
/-!
# 第8.41節：固有基底での (72)

辺の部分関数 `scI`（成分 `γ c` の `(γ c, c) ↦ (γ c, c + w)`）を `Eigen72` に渡し、
固有基底 `E` で係数を取り替える。新しい行は `N_e D₀^i` と `N_e Δ D₀^{b_j}`（`N_e = N E`）で、
`D₀`・`Δ` はともに対角。次元評価は `conc72_bound` から変わらない（`eigen72_bound`）。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule Matrix

variable {k v w : ℕ}

/- 辺の部分関数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def scI (hw : w < v) (γ : Fin v → Fin (k + 1)) : Idx k v w → Option (Idx k v w)
  | Sum.inl (i, c) => if γ c = i then some (Sum.inl (i, rot hw c)) else none
  | Sum.inr _ => none

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nd_scI (hw : w < v) (γ : Fin v → Fin (k + 1)) (α : Fin (k + 1) → ℂ) (αs : ℂ)
    {a b : Idx k v w} (h : scI hw γ a = some b) : nd α αs b = nd α αs a := by
  rcases a with ⟨i, c⟩ | c
  · simp only [scI] at h
    split_ifs at h
    cases h; rfl
  · simp [scI] at h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Em_nd (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (η : ℂ)
    (α : Fin (k + 1) → ℂ) (αs : ℂ) {b a : Idx k v w} (h : Em (scI hw γ) Δ η b a ≠ 0) :
    nd α αs b = nd α αs a := by
  by_cases hb : b = a
  · rw [hb]
  by_cases h1 : scI hw γ a = some b
  · exact nd_scI hw γ α αs h1
  by_cases h2 : sc2 (scI hw γ) a = some b
  · unfold sc2 at h2
    rcases hc : scI hw γ a with _ | c
    · rw [hc] at h2; simp at h2
    · rw [hc, Option.bind_some] at h2
      rw [nd_scI hw γ α αs h2, nd_scI hw γ α αs hc]
  · exact absurd (by simp [Em, hb, h1, h2]) h

/- `N T` の列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_crd_Tm (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (η : ℂ)
    (t : Fin v) (a : Idx k v w) :
    ∑ a', (if crd hw a' = t then (1 : ℂ) else 0) * Tm (scI hw γ) Δ η a' a =
      (if crd hw a = t then Δ a else 0) + (if a = edgeSrc hw γ t then η⁻¹ else 0) := by
  simp only [Tm, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  congr 1
  · rw [sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rcases a with ⟨i, c⟩ | c
    · simp only [scI, edgeSrc]
      by_cases hγ : γ c = i
      · rw [sum_eq_single (Sum.inl (i, rot hw c) : Idx k v w)
          (fun b _ hb => by simp [hγ, Ne.symm hb]) (by simp)]
        simp only [hγ, if_true, crd_inl]
        by_cases ht : rot hw c = t
        · subst ht; simp [hγ]
        · have : ¬ (Sum.inl (i, c) : Idx k v w) = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) := by
            intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
            exact ht (by rw [h.2]; simp)
          simp [ht, this]
      · have : ¬ (Sum.inl (i, c) : Idx k v w) = Sum.inl (γ ((rot hw).symm t), (rot hw).symm t) := by
          intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h
          exact hγ (by rw [h.1, ← h.2])
        simp [hγ, this]
    · simp [scI, edgeSrc]

/- 固有基底での `N_e = N E`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def Ne (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (η : ℂ)
    (c : Fin v) (a : Idx k v w) : ℂ :=
  ∑ b, (if crd hw b = c then (1 : ℂ) else 0) * Em (scI hw γ) Δ η b a

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mulRows_Arow (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (η : ℂ)
    (α : Fin (k + 1) → ℂ) (αs : ℂ) :
    mulRows (Em (scI hw γ) Δ η)ᵀ (Arow hw α αs) =
      fun i c a => Ne hw γ Δ η c a * nd α αs a ^ i := by
  funext i c a
  simp only [mulRows, transpose_apply, Ne, Arow, sum_mul]
  refine sum_congr rfl (fun b _ => ?_)
  by_cases h : Em (scI hw γ) Δ η b a = 0
  · simp [h]
  · rw [Em_nd hw γ Δ η α αs h]; split_ifs <;> ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mulRows_OutN (hw : w < v) (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ)
    (hP : PathCond (scI hw γ) Δ) (η : ℂ) (α : Fin (k + 1) → ℂ) (αs : ℂ) (b : ℕ → ℕ) :
    mulRows (Em (scI hw γ) Δ η)ᵀ (OutN hw α αs γ Δ η b) =
      fun j c a => Ne hw γ Δ η c a * Δ a * nd α αs a ^ b j := by
  funext j c a
  simp only [mulRows, transpose_apply, OutN]
  -- `Σ_b E_{b a} (N T)_{c b} nd_b^{b_j} = nd_a^{b_j} (N T E)_{c a}`
  have h1 : ∀ x, Em (scI hw γ) Δ η x a *
      (((if crd hw x = c then Δ x else 0) + (if x = edgeSrc hw γ c then η⁻¹ else 0)) *
        nd α αs x ^ b j) =
      nd α αs a ^ b j * (Em (scI hw γ) Δ η x a *
        ∑ a', (if crd hw a' = c then (1 : ℂ) else 0) * Tm (scI hw γ) Δ η a' x) := by
    intro x
    rw [sum_crd_Tm]
    by_cases h : Em (scI hw γ) Δ η x a = 0
    · simp [h]
    · rw [Em_nd hw γ Δ η α αs h]; ring
  simp only [h1, ← mul_sum]
  have h2 : ∑ x, Em (scI hw γ) Δ η x a *
      ∑ a', (if crd hw a' = c then (1 : ℂ) else 0) * Tm (scI hw γ) Δ η a' x =
      ∑ a', (if crd hw a' = c then (1 : ℂ) else 0) * (Tm (scI hw γ) Δ η * Em (scI hw γ) Δ η) a' a := by
    simp only [mul_sum, Matrix.mul_apply]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  rw [h2]
  simp only [TE_eq hP η, mul_diagonal, Ne, sum_mul]
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

/- **固有基底での (72) の次元評価。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eigen72_bound (hw : w < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0)
    (γ : Fin v → Fin (k + 1)) (Δ : Idx k v w → ℂ) (hP : PathCond (scI hw γ) Δ)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) (T' : Finset ℂ) :
    ∃ η, η ∉ T' ∧ η ≠ 0 ∧
      finrank ℂ (Sol72 S (fun i c a => Ne hw γ Δ η c a * nd α αs a ^ i)
        (fun j c a => Ne hw γ Δ η c a * Δ a * nd α αs a ^ b j) b) ≤
        u S + (k * v + w) - (b S + 1) * v := by
  obtain ⟨η, h1, h2, h3⟩ := conc72_bound hw α hα hα0 αs hαs hαs0 γ Δ S b u hu0 hus hb T'
  refine ⟨η, h1, h2, ?_⟩
  rw [← mulRows_Arow hw γ Δ η α αs, ← mulRows_OutN hw γ Δ hP η α αs b,
    finrank_sol72_mulRows _ (by rw [det_transpose, det_Em hP]; exact isUnit_one)]
  exact h3

end RectangularH3.DuetU2
end

/- DuetU2.Orbit -/
section
/-!
# 置換の軌道に沿った一次漸化式（第6.12節の左核の計算の準備）

`x_i = c_i x_{π i}`（全ての `i`）を満たすベクトル `x` を、置換 `π` の軌道ごとに調べる。
`J(t) = I + S D(t)` の左核の方程式はこの形になる（`c_i = -β_i t^{e_i}`）。
-/

namespace RectangularH3.DuetU2

open Function Finset

variable {n : Type*} (π : Equiv.Perm n)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem iterate_orderOf [Finite n] (i : n) : π^[orderOf π] i = i := by
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem minimalPeriod_perm_pos [Finite n] (i : n) : 0 < minimalPeriod π i :=
  IsPeriodicPt.minimalPeriod_pos (orderOf_pos π) (iterate_orderOf π i)

/- 同じ軌道の点は `π^[k] i`（`k < 周期`）と一意に書ける。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_iterate_lt [Finite n] (i j : n) (h : π.SameCycle i j) :
    ∃ k < minimalPeriod π i, π^[k] i = j := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  refine ⟨k % minimalPeriod π i, Nat.mod_lt _ (minimalPeriod_perm_pos π i), ?_⟩
  rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hk]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem iterate_inj_lt (i : n) {k k' : ℕ} (hk : k < minimalPeriod π i)
    (hk' : k' < minimalPeriod π i) (h : π^[k] i = π^[k'] i) : k = k' :=
  (iterate_eq_iterate_iff_of_lt_minimalPeriod hk hk').mp h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sameCycle_iterate (i : n) (k : ℕ) : π.SameCycle i (π^[k] i) :=
  ⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩

variable {K : Type*} [Field K]

/- (K1) 漸化式を `k` 回たどる。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rec_iterate (c : n → K) (x : n → K) (hx : ∀ i, x i = c i * x (π i)) (i : n) (k : ℕ) :
    x i = (∏ m ∈ range k, c (π^[m] i)) * x (π^[k] i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, prod_range_succ, hx (π^[k] i), iterate_succ_apply']
    ring

/- (K2) 零でない値をもつ軌道では、周期分の積は 1。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rec_prod_one (c : n → K) (x : n → K) (hx : ∀ i, x i = c i * x (π i)) (i : n)
    (hxi : x i ≠ 0) : ∏ m ∈ range (minimalPeriod π i), c (π^[m] i) = 1 := by
  have h := rec_iterate π c x hx i (minimalPeriod π i)
  rw [iterate_minimalPeriod] at h
  have : (∏ m ∈ range (minimalPeriod π i), c (π^[m] i)) * x i = 1 * x i := by
    rw [one_mul]; exact h.symm
  exact mul_right_cancel₀ hxi this

/- (K3) 係数が全て零でなければ、一点の値で軌道上の値が決まる。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rec_iterate_eq (c : n → K) (hc : ∀ i, c i ≠ 0) (x : n → K)
    (hx : ∀ i, x i = c i * x (π i)) (i : n) (k : ℕ) :
    x (π^[k] i) = (∏ m ∈ range k, c (π^[m] i))⁻¹ * x i := by
  have h := rec_iterate π c x hx i k
  have hp : (∏ m ∈ range k, c (π^[m] i)) ≠ 0 := prod_ne_zero_iff.mpr (fun m _ => hc _)
  rw [h, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rec_zero_on_orbit [Finite n] (c : n → K) (hc : ∀ i, c i ≠ 0) (x : n → K)
    (hx : ∀ i, x i = c i * x (π i)) (i j : n) (hij : π.SameCycle i j) (hxi : x i = 0) :
    x j = 0 := by
  obtain ⟨k, -, rfl⟩ := exists_iterate_lt π i j hij
  rw [rec_iterate_eq π c hc x hx i k, hxi, mul_zero]

/- (K4) 周期分の積が 1 なら、軌道上にだけ値をもつ解で `x r = 1` となるものがある。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rec_exists [Finite n] (c : n → K) (hc : ∀ i, c i ≠ 0) (r : n)
    (hprod : ∏ m ∈ range (minimalPeriod π r), c (π^[m] r) = 1) :
    ∃ x : n → K, (∀ i, x i = c i * x (π i)) ∧ x r = 1 ∧ (∀ j, ¬ π.SameCycle r j → x j = 0) := by
  classical
  set L := minimalPeriod π r with hL
  have hL0 : 0 < L := minimalPeriod_perm_pos π r
  -- 軌道上の点の番号
  let idx : n → ℕ := fun j =>
    if h : π.SameCycle r j then Classical.choose (exists_iterate_lt π r j h) else 0
  have hidx : ∀ j (h : π.SameCycle r j), idx j < L ∧ π^[idx j] r = j := by
    intro j h
    simp only [idx, dif_pos h]
    exact Classical.choose_spec (exists_iterate_lt π r j h)
  have hidx_eq : ∀ k, k < L → idx (π^[k] r) = k := by
    intro k hk
    have h := hidx _ (sameCycle_iterate π r k)
    exact iterate_inj_lt π r h.1 hk h.2
  let x : n → K := fun j =>
    if π.SameCycle r j then (∏ m ∈ range (idx j), c (π^[m] r))⁻¹ else 0
  refine ⟨x, fun i => ?_, ?_, fun j hj => by simp [x, hj]⟩
  · by_cases hi : π.SameCycle r i
    · have hpi : π.SameCycle r (π i) := hi.trans (Equiv.Perm.SameCycle.refl π i |>.apply_right)
      obtain ⟨hk, hki⟩ := hidx i hi
      set k := idx i with hkdef
      have hπi : π i = π^[k + 1] r := by rw [iterate_succ_apply', hki]
      simp only [x, if_pos hi, if_pos hpi]
      by_cases hk1 : k + 1 < L
      · have e2 : idx (π i) = k + 1 := by rw [hπi]; exact hidx_eq _ hk1
        rw [e2, prod_range_succ, hki, mul_inv]
        have hci : c i ≠ 0 := hc i
        rw [mul_comm ((∏ m ∈ range k, c (π^[m] r))⁻¹), ← mul_assoc, mul_inv_cancel₀ hci, one_mul]
      · have hkL : k + 1 = L := by omega
        have hπr : π i = r := by rw [hπi, hkL, iterate_minimalPeriod]
        rw [hπr]
        have hr : idx r = 0 := by
          have := hidx_eq 0 hL0; simpa using this
        rw [hr, prod_range_zero, inv_one, mul_one]
        rw [← hkL, prod_range_succ, hki] at hprod
        exact inv_eq_of_mul_eq_one_right hprod
    · have hpi : ¬ π.SameCycle r (π i) := fun h => hi (h.trans
        ((Equiv.Perm.SameCycle.refl π i).apply_right).symm)
      simp [x, hi, hpi]
  · have hr : idx r = 0 := by have := hidx_eq 0 hL0; simpa using this
    simp [x, hr, Equiv.Perm.SameCycle.refl]

end RectangularH3.DuetU2
end

/- DuetU2.StripDet -/
section
/-!
# `J(T) = I + S D(T)` の行列式と左核（第6.12節）

* 左核の方程式：`x J(t) = 0` ⇔ 全ての `i` で `x_i = -β_i t^{e_i} x_{π i}`（`vecMul_strip_eq_zero_iff`）。
* `J(0) = I` なので `det J ≠ 0`（`det_strip_ne_zero`）。
* 列の次数から `deg det J ≤ Σ e_j`（`natDegree_det_strip_le`）。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_apply (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (k i : n) :
    stripMatrix π β e k i = (if k = i then 1 else 0) + (if k = π i then C (β i) else 0) * X ^ e i := by
  simp only [stripMatrix, Matrix.add_apply, one_apply, mul_diagonal, map_apply, monomialMatrix,
    of_apply]
  split_ifs <;> simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem vecMul_strip_eval_apply (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (t : K)
    (x : n → K) (i : n) :
    (x ᵥ* (stripMatrix π β e).map (eval t)) i = x i + x (π i) * (β i * t ^ e i) := by
  simp only [vecMul, dotProduct, map_apply, strip_apply, eval_add, eval_mul, eval_pow, eval_X,
    apply_ite (eval t), eval_one, eval_zero, eval_C, mul_add, Finset.sum_add_distrib, ite_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/- 左核の方程式。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem vecMul_strip_eq_zero_iff (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (t : K)
    (x : n → K) :
    x ᵥ* (stripMatrix π β e).map (eval t) = 0 ↔ ∀ i, x i = (-(β i) * t ^ e i) * x (π i) := by
  constructor
  · intro h i
    have := congrFun h i
    rw [vecMul_strip_eval_apply, Pi.zero_apply] at this
    rw [eq_neg_of_add_eq_zero_left this]; ring
  · intro h
    funext i
    rw [vecMul_strip_eval_apply, Pi.zero_apply, h i]
    ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_eval_zero (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (he : ∀ j, 1 ≤ e j) :
    (stripMatrix π β e).map (eval 0) = 1 := by
  refine Matrix.ext fun k i => ?_
  rw [map_apply, strip_apply, eval_add, eval_mul, eval_pow, eval_X,
    zero_pow (by have := he i; omega), mul_zero, add_zero, one_apply]
  split_ifs <;> simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem det_strip_ne_zero (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (he : ∀ j, 1 ≤ e j) :
    (stripMatrix π β e).det ≠ 0 := by
  intro h
  have := (Polynomial.evalRingHom (0 : K)).map_det (stripMatrix π β e)
  rw [h, map_zero] at this
  have h1 : ((Polynomial.evalRingHom (0 : K)).mapMatrix (stripMatrix π β e)) = 1 := by
    rw [← strip_eval_zero π β e he]; rfl
  rw [h1, det_one] at this
  exact zero_ne_one this

/- 列 `i` の成分の次数は `e i` 以下。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem natDegree_strip_le (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) (k i : n) :
    (stripMatrix π β e k i).natDegree ≤ e i := by
  rw [strip_apply]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp
  · refine (natDegree_mul_le).trans ?_
    split_ifs <;> simp

/- 行列式の次数は `Σ e_j` 以下。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem natDegree_det_strip_le (π : Equiv.Perm n) (β : n → K) (e : n → ℕ) :
    (stripMatrix π β e).det.natDegree ≤ ∑ j, e j := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  exact Finset.sum_le_sum (fun i _ => natDegree_strip_le π β e (σ i) i)

end RectangularH3.DuetU2
end

/- DuetU2.GoodBeta -/
section
/-!
# 相異なる根と一次元の左核をもつ `β` の存在（第6.12節）

論文：「各巡回成分の行列式は `1+βT^h`。各 `β` を別々に選んで根を重ねなければ、全体で `m'` 個の
相異なる非零根がある。…左核は1次元である。」

ここでは複素数上で、置換 `π` の各軌道 `O` の代表点にだけ重み `λ_O = (2^{idx O})^{h_O}` を置き
（他は `β = -1`）、根を `t = 2^{-idx O} ζ^k`（`ζ` は 1 の原始 `h_O` 乗根、`k < h_O`）と具体的に与える。
軌道ごとに絶対値が異なるので根は重ならず、左核は一次元。行列式の次数 `≤ Σ e_j = Σ h_O` と合わせ、
`det J = c ∏ (T - t)` を得る（`exists_good_beta`）。行列式の巡回成分への分解は使わない。
-/

namespace RectangularH3.DuetU2

open Polynomial Matrix Finset Function

variable {n : Type*} [Fintype n] [DecidableEq n] (π : Equiv.Perm n) (e : n → ℕ)

/- 軌道の型。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Orb := Quotient (Equiv.Perm.SameCycle.setoid π)

/- 軌道の代表点。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def rep (q : Orb π) : n := Quotient.out q

/- 軌道の重み付き長さ `h_O = Σ_{m < 周期} e(π^m r)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def orbH (q : Orb π) : ℕ :=
  ∑ m ∈ range (minimalPeriod π (rep π q)), e (π^[m] (rep π q))

omit [Fintype n] [DecidableEq n] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rep_mk_sameCycle (j : n) :
    π.SameCycle (rep π (Quotient.mk _ j)) j := by
  have := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) j
  exact this

omit [Fintype n] [DecidableEq n] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mk_iterate_rep (q : Orb π) (m : ℕ) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid π) (π^[m] (rep π q))) = q := by
  exact (Quotient.sound (sameCycle_iterate π (rep π q) m).symm).trans (Quotient.out_eq q)

omit [DecidableEq n] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem orbH_pos (he : ∀ j, 1 ≤ e j) (q : Orb π) : 1 ≤ orbH π e q := by
  unfold orbH
  have hL := minimalPeriod_perm_pos π (rep π q)
  calc 1 ≤ e (π^[0] (rep π q)) := he _
    _ ≤ _ := Finset.single_le_sum (f := fun m => e (π^[m] (rep π q))) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hL)

omit [DecidableEq n] in
/- `Σ_O h_O = Σ_j e_j`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_orbH [Fintype (Orb π)] : ∑ q : Orb π, orbH π e q = ∑ j, e j := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun j => (Quotient.mk _ j : Orb π)) e]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  unfold orbH
  refine Finset.sum_bij (fun m _ => π^[m] (rep π q)) (fun m _ => ?_)
    (fun m₁ h₁ m₂ h₂ h => ?_) (fun j hj => ?_) (fun m _ => rfl)
  · simp [Finset.mem_filter, mk_iterate_rep]
  · exact iterate_inj_lt π _ (Finset.mem_range.mp h₁) (Finset.mem_range.mp h₂) h
  · have hq : Quotient.mk _ j = q := (Finset.mem_filter.mp hj).2
    have hs : π.SameCycle (rep π q) j := by rw [← hq]; exact rep_mk_sameCycle π j
    obtain ⟨k, hk, hkj⟩ := exists_iterate_lt π _ j hs
    exact ⟨k, Finset.mem_range.mpr hk, hkj⟩

section Complex

open Complex

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable instance : Fintype (Orb π) := Fintype.ofFinite _

/- 軌道の番号。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def idx (q : Orb π) : ℕ := (Fintype.equivFin (Orb π) q : ℕ)

omit [DecidableEq n] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem idx_injective : Function.Injective (idx π) := by
  intro a b h
  exact (Fintype.equivFin (Orb π)).injective (Fin.ext h)

/- 代表点の重み `λ_O = (2^{idx O})^{h_O}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def lam (q : Orb π) : ℂ := ((2 : ℂ) ^ idx π q) ^ orbH π e q

/- 選んだ `β`：代表点で `-λ_O`、他で `-1`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def betaG (j : n) : ℂ :=
  if j = rep π (Quotient.mk _ j) then -(lam π e (Quotient.mk _ j)) else -1

omit [DecidableEq n] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lam_ne_zero (q : Orb π) : lam π e q ≠ 0 := by
  unfold lam; exact pow_ne_zero _ (pow_ne_zero _ two_ne_zero)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem betaG_ne_zero (j : n) : betaG π e j ≠ 0 := by
  unfold betaG; split_ifs
  · exact neg_ne_zero.mpr (lam_ne_zero π e _)
  · exact neg_ne_zero.mpr one_ne_zero

/- 軌道を一周する積は `λ_O t^{h_O}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem prod_orbit (q : Orb π) (t : ℂ) :
    ∏ m ∈ range (minimalPeriod π (rep π q)),
      (-(betaG π e (π^[m] (rep π q))) * t ^ e (π^[m] (rep π q))) = lam π e q * t ^ orbH π e q := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  obtain ⟨L, hL⟩ : ∃ L, minimalPeriod π (rep π q) = L + 1 :=
    ⟨minimalPeriod π (rep π q) - 1, by have := minimalPeriod_perm_pos π (rep π q); omega⟩
  rw [hL, Finset.prod_range_succ']
  have h0 : -(betaG π e (π^[0] (rep π q))) = lam π e q := by
    have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid π) (rep π q) = q := Quotient.out_eq q
    simp only [iterate_zero, id_eq, betaG, hq, if_true, neg_neg]
  rw [h0, Finset.prod_eq_one, one_mul]
  intro m hm
  have hm' : m + 1 < minimalPeriod π (rep π q) := by rw [hL]; simpa using hm
  have hne : π^[m + 1] (rep π q) ≠ rep π q := by
    intro h
    have := iterate_inj_lt π (rep π q) hm' (minimalPeriod_perm_pos π _) (by rw [h]; rfl)
    omega
  have hmk := mk_iterate_rep π q (m + 1)
  simp only [betaG, hmk, if_neg hne, neg_neg]

/- 根の候補 `t_{O,k} = 2^{-idx O} ζ^k`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def rootPt (q : Orb π) (k : ℕ) : ℂ :=
  ((2 : ℂ) ^ idx π q)⁻¹ * exp (2 * Real.pi * I / orbH π e q) ^ k

variable (he : ∀ j, 1 ≤ e j)

omit [DecidableEq n] in
include he in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem orbH_ne_zero (q : Orb π) : (orbH π e q : ℂ) ≠ 0 := by
  have := orbH_pos π e he q; exact_mod_cast (by omega : orbH π e q ≠ 0)

omit [DecidableEq n] in
include he in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lam_rootPt (q : Orb π) (k : ℕ) : lam π e q * rootPt π e q k ^ orbH π e q = 1 := by
  have hz := (isPrimitiveRoot_exp (orbH π e q) (by have := orbH_pos π e he q; omega)).pow_eq_one
  unfold lam rootPt
  set z := exp (2 * Real.pi * I / orbH π e q) with hzdef
  have hz' : (z ^ k) ^ orbH π e q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  rw [mul_pow, hz', mul_one, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ two_ne_zero))]

omit [DecidableEq n] in
include he in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rootPt_ne_zero (q : Orb π) (k : ℕ) : rootPt π e q k ≠ 0 := by
  intro h
  have := lam_rootPt π e he q k
  rw [h, zero_pow (by have := orbH_pos π e he q; omega), mul_zero] at this
  exact zero_ne_one this

omit [DecidableEq n] in
include he in
/- `λ_O t^{h_O} = 1` なら `‖t‖ = 2^{-idx O}`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem norm_of_lam (q : Orb π) (t : ℂ) (h : lam π e q * t ^ orbH π e q = 1) :
    ‖t‖ = ((2 : ℝ) ^ idx π q)⁻¹ := by
  have hh : orbH π e q ≠ 0 := by have := orbH_pos π e he q; omega
  have h1 : ‖t‖ ^ orbH π e q = (((2 : ℝ) ^ idx π q)⁻¹) ^ orbH π e q := by
    have := congrArg (fun z : ℂ => ‖z‖) h
    simp only [norm_mul, norm_pow, norm_one, lam, Complex.norm_ofNat] at this
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_right this
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) hh).mp h1

omit [DecidableEq n] in
include he in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem idx_eq_of_lam (q q' : Orb π) (t : ℂ) (h : lam π e q * t ^ orbH π e q = 1)
    (h' : lam π e q' * t ^ orbH π e q' = 1) : q = q' := by
  have e1 := norm_of_lam π e he q t h
  have e2 := norm_of_lam π e he q' t h'
  rw [e1] at e2
  have e3 : (2 : ℝ) ^ idx π q = 2 ^ idx π q' := inv_injective e2
  exact idx_injective π (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast e3))

omit [DecidableEq n] in
include he in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rootPt_injective (q q' : Orb π) (k k' : ℕ) (hk : k < orbH π e q) (hk' : k' < orbH π e q')
    (h : rootPt π e q k = rootPt π e q' k') : q = q' ∧ k = k' := by
  have hq : q = q' := idx_eq_of_lam π e he q q' (rootPt π e q k) (lam_rootPt π e he q k)
    (by rw [h]; exact lam_rootPt π e he q' k')
  subst hq
  refine ⟨rfl, ?_⟩
  have hz := isPrimitiveRoot_exp (orbH π e q) (by have := orbH_pos π e he q; omega)
  unfold rootPt at h
  have h2 := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ two_ne_zero)) h
  exact hz.pow_inj hk hk' h2

/- 左核の方程式の係数。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def cG (t : ℂ) (j : n) : ℂ := -(betaG π e j) * t ^ e j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem kernel_iff (t : ℂ) (x : n → ℂ) :
    x ᵥ* (stripMatrix π (betaG π e) e).map (eval t) = 0 ↔ ∀ i, x i = cG π e t i * x (π i) :=
  vecMul_strip_eq_zero_iff π (betaG π e) e t x

include he in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cG_ne_zero (q : Orb π) (k : ℕ) (j : n) : cG π e (rootPt π e q k) j ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (betaG_ne_zero π e j)) (pow_ne_zero _ (rootPt_ne_zero π e he q k))

include he in
/- 各根の候補で、軌道 `O` 上にだけ値をもつ左核の元がある。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem kernel_exists (q : Orb π) (k : ℕ) :
    ∃ x : n → ℂ, x ᵥ* (stripMatrix π (betaG π e) e).map (eval (rootPt π e q k)) = 0 ∧
      x (rep π q) = 1 ∧ (∀ j, ¬ π.SameCycle (rep π q) j → x j = 0) := by
  obtain ⟨x, hx, h1, h2⟩ := rec_exists π (cG π e (rootPt π e q k)) (cG_ne_zero π e he q k)
    (rep π q) (by unfold cG; rw [prod_orbit]; exact lam_rootPt π e he q k)
  exact ⟨x, (kernel_iff π e _ x).mpr hx, h1, h2⟩

include he in
/- 左核は一次元。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem kernel_unique (q : Orb π) (k : ℕ) (x₀ x : n → ℂ)
    (hx₀ : x₀ ᵥ* (stripMatrix π (betaG π e) e).map (eval (rootPt π e q k)) = 0)
    (h0 : x₀ (rep π q) = 1) (hs₀ : ∀ j, ¬ π.SameCycle (rep π q) j → x₀ j = 0)
    (hx : x ᵥ* (stripMatrix π (betaG π e) e).map (eval (rootPt π e q k)) = 0) :
    x = x (rep π q) • x₀ := by
  set t := rootPt π e q k
  have hc := cG_ne_zero π e he q k
  rw [kernel_iff] at hx₀ hx
  funext j
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hj : π.SameCycle (rep π q) j
  · obtain ⟨k', -, rfl⟩ := exists_iterate_lt π _ j hj
    rw [rec_iterate_eq π _ hc x hx, rec_iterate_eq π _ hc x₀ hx₀, h0, mul_one]
    ring
  · rw [hs₀ j hj, mul_zero]
    by_contra hxj
    set q' : Orb π := Quotient.mk _ j
    have hr' : π.SameCycle (rep π q') j := rep_mk_sameCycle π j
    have hxr' : x (rep π q') ≠ 0 := fun h0' =>
      hxj (rec_zero_on_orbit π _ hc x hx _ _ hr' h0')
    have hp := rec_prod_one π _ x hx _ hxr'
    unfold cG at hp
    rw [prod_orbit] at hp
    have hqq : q' = q := idx_eq_of_lam π e he q' q t hp (lam_rootPt π e he q k)
    exact hj (by rw [← hqq]; exact hr')

/- 根の集合。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def rootSet : Finset ℂ :=
  Finset.univ.image (fun s : (Σ q : Orb π, Fin (orbH π e q)) => rootPt π e s.1 s.2)

omit [DecidableEq n] in
include he in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem card_rootSet : (rootSet π e).card = ∑ j, e j := by
  classical
  rw [rootSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_sigma]
  · simp only [Fintype.card_fin]; exact sum_orbH π e
  · rintro ⟨q, k⟩ ⟨q', k'⟩ h
    obtain ⟨hq, hk⟩ := rootPt_injective π e he q q' k k' k.2 k'.2 h
    subst hq
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    exact Fin.ext hk

include he in
/- **第6.12節の根の選択。** `β` を選ぶと、`det J` は相異なる `Σ e_j` 個の根の積の定数倍で、
各根での左核は一次元。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_good_beta :
    ∃ β : n → ℂ, (∀ j, β j ≠ 0) ∧ ∃ U : Finset ℂ, U.card = ∑ j, e j ∧
      ∃ c : ℂ, c ≠ 0 ∧ (stripMatrix π β e).det = C c * ∏ u : U, (X - C (u : ℂ)) ∧
      ∃ ζ : U → n → ℂ, (∀ u : U, ζ u ᵥ* (stripMatrix π β e).map (eval (u : ℂ)) = 0) ∧
        (∀ (u : U) (x : n → ℂ), x ᵥ* (stripMatrix π β e).map (eval (u : ℂ)) = 0 →
          ∃ a : ℂ, x = a • ζ u) := by
  classical
  refine ⟨betaG π e, betaG_ne_zero π e, rootSet π e, card_rootSet π e he, ?_⟩
  set D := (stripMatrix π (betaG π e) e).det with hD
  have hD0 : D ≠ 0 := det_strip_ne_zero π _ e he
  -- 各点の表示
  have hmem : ∀ u ∈ rootSet π e, ∃ s : (Σ q : Orb π, Fin (orbH π e q)), rootPt π e s.1 s.2 = u := by
    intro u hu
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hu
    exact ⟨s, hs⟩
  -- 各点は根
  have hroot : ∀ u ∈ rootSet π e, u ∈ D.roots := by
    intro u hu
    obtain ⟨⟨q, k⟩, rfl⟩ := hmem u hu
    obtain ⟨x, hx, h1, -⟩ := kernel_exists π e he q k
    have hx0 : x ≠ 0 := fun h => by rw [h] at h1; simp at h1
    have hdet := exists_vecMul_eq_zero_iff.mp ⟨x, hx0, hx⟩
    rw [mem_roots hD0, IsRoot.def]
    have := (Polynomial.evalRingHom (rootPt π e q k)).map_det (stripMatrix π (betaG π e) e)
    rw [coe_evalRingHom] at this
    rw [hD, this]
    exact hdet
  -- 次数と根の個数
  have hsub : rootSet π e ⊆ D.roots.toFinset := fun u hu => Multiset.mem_toFinset.mpr (hroot u hu)
  have hdeg : D.natDegree ≤ (rootSet π e).card := by
    rw [card_rootSet π e he]; exact natDegree_det_strip_le π _ e
  have hc1 := Finset.card_le_card hsub
  have hc2 : D.roots.toFinset.card ≤ Multiset.card D.roots := Multiset.toFinset_card_le _
  have hc3 := card_roots' D
  have hnodup : D.roots.Nodup := by
    rw [← Multiset.dedup_eq_self]
    refine Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) ?_
    rw [← Multiset.card_toFinset]; omega
  have hset : D.roots.toFinset = rootSet π e :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hcard : Multiset.card D.roots = D.natDegree := by
    have := Multiset.toFinset_card_of_nodup hnodup; omega
  refine ⟨D.leadingCoeff, leadingCoeff_ne_zero.mpr hD0, ?_, ?_⟩
  · have hval : D.roots = (rootSet π e).val := by
      rw [← hset, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hval] at hfac
    rw [Finset.prod_coe_sort (rootSet π e) (fun u => X - C u), Finset.prod_eq_multiset_prod]
    exact hfac.symm
  · -- 左核の生成元
    let sOf : rootSet π e → (Σ q : Orb π, Fin (orbH π e q)) :=
      fun u => Classical.choose (hmem u.1 u.2)
    have hsOf : ∀ u : rootSet π e, rootPt π e (sOf u).1 (sOf u).2 = u :=
      fun u => Classical.choose_spec (hmem u.1 u.2)
    let ζ : rootSet π e → n → ℂ :=
      fun u => Classical.choose (kernel_exists π e he (sOf u).1 (sOf u).2)
    have hζ : ∀ u, ζ u ᵥ* (stripMatrix π (betaG π e) e).map
          (eval (rootPt π e (sOf u).1 (sOf u).2)) = 0 ∧ ζ u (rep π (sOf u).1) = 1 ∧
        (∀ j, ¬ π.SameCycle (rep π (sOf u).1) j → ζ u j = 0) :=
      fun u => Classical.choose_spec (kernel_exists π e he (sOf u).1 (sOf u).2)
    refine ⟨ζ, fun u => ?_, fun u x hx => ?_⟩
    · have := (hζ u).1; rwa [hsOf u] at this
    · rw [← hsOf u] at hx
      exact ⟨x (rep π (sOf u).1),
        kernel_unique π e he _ _ (ζ u) x (hζ u).1 (hζ u).2.1 (hζ u).2.2 hx⟩

end Complex

end RectangularH3.DuetU2

/-! ## 第6.12〜6.13節の結論（複素数） -/

namespace RectangularH3.DuetU2

open Polynomial Matrix Finset

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_stripExp {ℓ v q : ℕ} (hv : v < ℓ) : ∑ j : Fin ℓ, stripExp ℓ v q j = q * ℓ + v := by
  classical
  have h1 : ∀ j : Fin ℓ, stripExp ℓ v q j = q + (if (j : ℕ) < ℓ - v then 0 else 1) := by
    intro j; unfold stripExp; split_ifs <;> rfl
  have hc : #{j : Fin ℓ | ¬ (j : ℕ) < ℓ - v} = v := by
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
      (fun j : Fin ℓ => (j : ℕ) < ℓ - v)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h2
    omega
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite, Finset.sum_const_zero,
    zero_add, Finset.sum_const, smul_eq_mul, mul_one, hc]
  ring

/- **第6.12〜6.13節（第8.26〜8.27節）の階数の主張。** `ℓ > v`、`q ≥ 2`、`p = qℓ + v` とする。
相異なる `p` 個の複素数 `t_u` と第三ベクトル `ζ_u` を選ぶと、長さ `ℓ` の列 `X_0, X_1, …` について
各区間の理想的な検査 `ζ_u ⬝ F_m(t_u) = 0`（全ての `u`、`m < nI`）と、覆われないマスの座標が
零であることから、全ての列が零になる。すなわち検査は独立で、解の次元は `Kℓ - nI·p` 以下。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip_rank_complex {ℓ v q : ℕ} (hv : v < ℓ) (hq : 2 ≤ q) :
    ∃ β : Fin ℓ → ℂ, (∀ j, β j ≠ 0) ∧ ∃ U : Finset ℂ, U.card = q * ℓ + v ∧
      ∃ ζ : U → Fin ℓ → ℂ, ∀ (X : ℕ → Fin ℓ → ℂ) (nI : ℕ),
        (∀ m, m < nI → ∀ u : U, ζ u ⬝ᵥ (fun k => (Fpoly X (startCol ℓ (q * ℓ + v) m)
          (width ℓ v q (startRow ℓ (q * ℓ + v) m)) k).eval (u : ℂ)) = 0) →
        (∀ (c : ℕ) (i : Fin ℓ), nI * (q * ℓ + v) ≤ c * ℓ + i → X c i = 0) →
        ∀ c, X c = 0 := by
  have he : ∀ j : Fin ℓ, 1 ≤ stripExp ℓ v q j := by
    intro j; unfold stripExp; split_ifs <;> omega
  obtain ⟨β, hβ, U, hU, c, hc, hdet, ζ, hζ, hker⟩ :=
    exists_good_beta (shiftPerm ℓ v hv) (stripExp ℓ v q) he
  refine ⟨β, hβ, U, by rw [hU, sum_stripExp hv], ζ, fun X nI hcheck hout => ?_⟩
  exact strip_zero_of_eval hv hq β hβ (fun u : U => (u : ℂ)) Subtype.val_injective c hc hdet ζ hζ
    hker X nI hcheck hout

end RectangularH3.DuetU2
end

/- DuetU2.Coloring72 -/
section
/-!
# 第8.41節：辺の色分けと三乗根の選び方

巡回 `π`（固定点なし）の各軌道で代表元からの位置 `pos` を取り、辺 `c → π c` を `pos c mod 2` で塗る。
同じ色の辺は三本続かない（`col_three`）。各頂点に同色の道での深さ `dep ∈ {0,1,2}` を与え、
`Δ = ω^dep`（`ω` は 1 の原始三乗根）とすると道の条件が成り立つ（`pathCond_scI`）。
-/

namespace RectangularH3.DuetU2

open Finset Function

section Pos


variable {n : Type*} [Fintype n] [DecidableEq n] (π : Equiv.Perm n)

/- 軌道の代表元。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def orep (c : n) : n := rep π (Quotient.mk (Equiv.Perm.SameCycle.setoid π) c)

/- 代表元からの位置。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def pos (c : n) : ℕ :=
  Classical.choose (exists_iterate_lt π (orep π c) c (rep_mk_sameCycle π c))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pos_spec (c : n) : pos π c < minimalPeriod π (orep π c) ∧ π^[pos π c] (orep π c) = c :=
  Classical.choose_spec (exists_iterate_lt π (orep π c) c (rep_mk_sameCycle π c))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem orep_perm (c : n) : orep π (π c) = orep π c := by
  unfold orep
  congr 1
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl π c))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pos_unique (c : n) (m : ℕ) (hm : m < minimalPeriod π (orep π c))
    (h : π^[m] (orep π c) = c) : pos π c = m :=
  iterate_inj_lt π _ (pos_spec π c).1 hm ((pos_spec π c).2.trans h.symm)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pos_perm (c : n) :
    pos π (π c) = if pos π c + 1 < minimalPeriod π (orep π c) then pos π c + 1 else 0 := by
  have hs := pos_spec π c
  have hL := minimalPeriod_perm_pos π (orep π c)
  split_ifs with h
  · refine pos_unique π (π c) _ (by rw [orep_perm]; exact h) ?_
    rw [orep_perm, iterate_succ_apply', hs.2]
  · have he : pos π c + 1 = minimalPeriod π (orep π c) := by omega
    refine pos_unique π (π c) 0 (by rw [orep_perm]; exact hL) ?_
    rw [orep_perm, iterate_zero_apply]
    have := iterate_minimalPeriod (f := π) (x := orep π c)
    rw [← he, iterate_succ_apply', hs.2] at this
    exact this.symm

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem two_le_period (hfix : ∀ c, π c ≠ c) (c : n) : 2 ≤ minimalPeriod π (orep π c) := by
  have hL := minimalPeriod_perm_pos π (orep π c)
  by_contra h
  have h1 : minimalPeriod π (orep π c) = 1 := by omega
  have := iterate_minimalPeriod (f := π) (x := orep π c)
  rw [h1, iterate_one] at this
  exact hfix _ this

/- 辺の色。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def col (c : n) : ℕ := pos π c % 2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem col_lt (c : n) : col π c < 2 := Nat.mod_lt _ (by norm_num)

/- **同じ色の辺は三本続かない。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem col_three (hfix : ∀ c, π c ≠ c) (c : n) :
    ¬ (col π c = col π (π c) ∧ col π (π c) = col π (π (π c))) := by
  rintro ⟨h1, h2⟩
  unfold col at h1 h2
  have e1 := pos_perm π c
  have e2 := pos_perm π (π c)
  rw [orep_perm] at e2
  have h2L := two_le_period π hfix c
  generalize pos π (π (π c)) = r at e2 h2
  generalize pos π (π c) = q at e1 e2 h1 h2
  generalize pos π c = p at e1 h1
  generalize minimalPeriod π (orep π c) = L at e1 e2 h2L
  subst e1 e2
  split_ifs at h1 h2 <;> omega

end Pos

section Path

variable {k v w : ℕ}

/- 成分の色（`0` または `1`）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def gamC (hk : 1 ≤ k) (hw : w < v) (c : Fin v) : Fin (k + 1) :=
  ⟨col (rot hw) c, by have := col_lt (rot hw) c; omega⟩

/- 同色の道での深さ。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def dep (hk : 1 ≤ k) (hw : w < v) (i : Fin (k + 1)) (c : Fin v) : ℕ :=
  if gamC hk hw ((rot hw).symm c) = i then
    (if gamC hk hw ((rot hw).symm ((rot hw).symm c)) = i then 2 else 1) else 0

/- 対角成分 `ω^dep`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def DeltaC (hk : 1 ≤ k) (hw : w < v) (ω : ℂ) : Idx k v w → ℂ
  | Sum.inl (i, c) => ω ^ dep hk hw i c
  | Sum.inr _ => 1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gamC_three (hk : 1 ≤ k) (hw : w < v) (hw0 : 0 < w) (c : Fin v) :
    ¬ (gamC hk hw c = gamC hk hw (rot hw c) ∧ gamC hk hw (rot hw c) = gamC hk hw (rot hw (rot hw c))) := by
  have hfix : ∀ c, rot hw c ≠ c := fun c h => by
    have := congrArg Fin.val h
    rw [rot_val] at this
    have hc := c.2
    rcases Nat.lt_or_ge (c + w) v with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this; omega
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at this; omega
  rintro ⟨h1, h2⟩
  apply col_three (rot hw) hfix c
  simp only [gamC, Fin.mk.injEq] at h1 h2
  exact ⟨h1, h2⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem scI_some (hk : 1 ≤ k) (hw : w < v) {a b : Idx k v w}
    (h : scI hw (gamC hk hw) a = some b) :
    ∃ i c, a = Sum.inl (i, c) ∧ b = Sum.inl (i, rot hw c) ∧ gamC hk hw c = i := by
  rcases a with ⟨i, c⟩ | c
  · simp only [scI] at h
    split_ifs at h with hγ
    cases h
    exact ⟨i, c, rfl, rfl, hγ⟩
  · simp [scI] at h

/- **道の条件。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pathCond_scI (hk : 1 ≤ k) (hw : w < v) (hw0 : 0 < w) (ω : ℂ) (hω : IsPrimitiveRoot ω 3) :
    PathCond (scI hw (gamC hk hw)) (DeltaC hk hw ω) := by
  have hne : ∀ p q : ℕ, p < 3 → q < 3 → p ≠ q → ω ^ p ≠ ω ^ q := fun p q hp hq hpq h =>
    hpq (hω.pow_inj hp hq h)
  have hdep_lt : ∀ i c, dep hk hw i c < 3 := fun i c => by
    unfold dep; split_ifs <;> omega
  have h3 := gamC_three hk hw hw0
  refine ⟨?_, ?_, ?_⟩
  · intro a b c hab hbc
    obtain ⟨i, x, rfl, rfl, hx⟩ := scI_some hk hw hab
    obtain ⟨i', y, hy1, rfl, hy⟩ := scI_some hk hw hbc
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hy1
    obtain ⟨rfl, rfl⟩ := hy1
    simp only [scI]
    rw [if_neg]
    intro hz
    exact h3 x ⟨hx.trans hy.symm, hy.trans hz.symm⟩
  · intro a b hab
    obtain ⟨i, x, rfl, rfl, hx⟩ := scI_some hk hw hab
    simp only [DeltaC]
    refine hne _ _ (hdep_lt _ _) (hdep_lt _ _) ?_
    have e1 : dep hk hw i (rot hw x) = if gamC hk hw ((rot hw).symm x) = i then 2 else 1 := by
      simp [dep, hx]
    rw [e1]
    unfold dep
    by_cases hp : gamC hk hw ((rot hw).symm x) = i
    · have hpp : ¬ gamC hk hw ((rot hw).symm ((rot hw).symm x)) = i := by
        intro hpp
        apply h3 ((rot hw).symm ((rot hw).symm x))
        simp only [Equiv.apply_symm_apply]
        exact ⟨hpp.trans hp.symm, hp.trans hx.symm⟩
      simp [hp, hpp]
    · simp [hp]
  · intro a b c hab hbc
    obtain ⟨i, x, rfl, rfl, hx⟩ := scI_some hk hw hab
    obtain ⟨i', y, hy1, rfl, hy⟩ := scI_some hk hw hbc
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hy1
    obtain ⟨rfl, rfl⟩ := hy1
    simp only [DeltaC]
    refine hne _ _ (hdep_lt _ _) (hdep_lt _ _) ?_
    have hp : ¬ gamC hk hw ((rot hw).symm x) = i := by
      intro hp
      apply h3 ((rot hw).symm x)
      simp only [Equiv.apply_symm_apply]
      exact ⟨hp.trans hx.symm, hx.trans hy.symm⟩
    have e0 : dep hk hw i x = 0 := by simp [dep, hp]
    have e2 : dep hk hw i (rot hw (rot hw x)) = 2 := by simp [dep, hx, hy]
    rw [e0, e2]; omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem DeltaC_cube (hk : 1 ≤ k) (hw : w < v) (ω : ℂ) (hω : IsPrimitiveRoot ω 3) (a : Idx k v w) :
    DeltaC hk hw ω a ^ 3 = 1 := by
  rcases a with ⟨i, c⟩ | c
  · simp only [DeltaC]; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · simp [DeltaC]

end Path

end RectangularH3.DuetU2
end

/- DuetU2.Reindex72 -/
section
/-!
# 連立系 (72)：指標の付け替えと `w = 0` の場合（第8.41節）

* `finrank_sol72_reindex`：点の指標を全単射で付け替えても解空間の次元は同じ。
* `w0_bound`：`w = 0` では `T` を第一成分に `ω ≠ 1` を掛ける対角行列とする（極限は取らない）。
  `ω` を掛けた出力の行 `N T D₀^{b_j}` の系の解は `C₀ = (ω - 1) α_0^{b_j} x_0` の系の解でもあり、
  `count72` の評価が成り立つ。
-/

namespace RectangularH3.DuetU2

open Finset Module Submodule

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {S v : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_sol72_reindex (e : ι' ≃ ι) (A Out : ℕ → Fin v → ι → ℂ) (b : ℕ → ℕ) :
    finrank ℂ (Sol72 S (fun i c a => A i c (e a)) (fun j c a => Out j c (e a)) b) =
      finrank ℂ (Sol72 S A Out b) := by
  let Φ : (Fin (S + 1) × ι → ℂ) ≃ₗ[ℂ] (Fin (S + 1) × ι' → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (Equiv.prodCongr (Equiv.refl _) e)
  have hΦ : ∀ Z x, Φ Z x = Z (x.1, e x.2) := fun Z x => rfl
  have hmap : (Sol72 S A Out b).map Φ.toLinearMap =
      Sol72 S (fun i c a => A i c (e a)) (fun j c a => Out j c (e a)) b := by
    ext W
    have key : ∀ Z : Fin (S + 1) × ι → ℂ, (Φ Z ∈ Sol72 S (fun i c a => A i c (e a))
        (fun j c a => Out j c (e a)) b ↔ Z ∈ Sol72 S A Out b) := by
      intro Z
      rw [mem_sol72_iff, mem_sol72_iff]
      simp only [hΦ]
      have hs : ∀ (j : Fin (S + 1)) (g : ι → ℂ), ∑ a, Z (j, e a) * g (e a) = ∑ a, Z (j, a) * g a :=
        fun j g => Equiv.sum_comp e (fun a => Z (j, a) * g a)
      simp only [hs]
    constructor
    · rintro ⟨Z, hZ, rfl⟩; exact (key Z).mpr hZ
    · intro hW
      refine ⟨Φ.symm W, (key _).mp (by simpa using hW), by simp⟩
  rw [← hmap, LinearEquiv.finrank_map_eq]

variable {k : ℕ}

/- `w = 0` での `T` の対角成分。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def thetaW0 (ω : ℂ) : Idx k v 0 → ℂ
  | Sum.inl (i, _) => if (i : ℕ) = 0 then ω else 1
  | Sum.inr _ => 1

/- `w = 0` での `N`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def NW0 (hw : 0 < v) (c : Fin v) (a : Idx k v 0) : ℂ := if crd hw a = c then 1 else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem w0_bound (hv : 0 < v) (α : Fin (k + 1) → ℂ) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (αs : ℂ) (hαs : ∀ i, α i ≠ αs) (hαs0 : αs ≠ 0) (ω : ℂ) (hω : ω ≠ 1)
    (S : ℕ) (b : ℕ → ℕ) (hb : ∀ j, j < S → b j = k) :
    finrank ℂ (Sol72 S (fun i c a => NW0 hv c a * nd α αs a ^ i)
      (fun j c a => NW0 hv c a * thetaW0 ω a * nd α αs a ^ b j) b) ≤
      0 + (k * v + 0) - (b S + 1) * v := by
  classical
  have hcard : ∀ c : Fin v, Fintype.card (Fib (k := k) (w := 0) hv c) = k + 1 := by
    intro c; rw [card_Fib]; simp
  set A : ℕ → Fin v → Idx k v 0 → ℂ := fun i c a => NW0 hv c a * nd α αs a ^ i with hA
  have hAA : A = Arow hv α αs := by
    funext i c a; simp only [hA, NW0, Arow]; split_ifs <;> simp
  set κ : ℕ → Fin v → ℂ := fun j _ => (ω - 1) * α 0 ^ b j with hκ
  refine le_trans (Submodule.finrank_mono ?_) (count72 hv α hα hα0 αs hαs hαs0 (fun _ => 0) κ
    (fun j t => mul_ne_zero (sub_ne_zero.mpr hω) (pow_ne_zero _ (hα0 0))) S b (fun _ => 0) rfl
    (fun j => by simp) (fun j hj => by simp [hb j hj]; omega))
  intro Z hZ
  rw [hAA] at hZ
  rw [mem_sol72_iff] at hZ ⊢
  obtain ⟨h0, h1, h2, h3⟩ := hZ
  -- 出力の行は `A_{b_j}` の行と `C₀` の行の和
  have hr : ∀ t : Fin v, (rot hv).symm t = t := by
    intro t
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by rw [rot_val]; simp [Nat.mod_eq_of_lt t.2])
  have hsplit : ∀ (j : Fin (S + 1)) (t : Fin v),
      ∑ a, Z (j, a) * (NW0 hv t a * thetaW0 ω a * nd α αs a ^ b j) =
      ∑ a, Z (j, a) * Arow hv α αs (b j) t a + ∑ a, Z (j, a) * Orow hv (fun _ => 0) κ j t a := by
    intro j t
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun a _ => ?_)
    rw [← mul_add]
    congr 1
    rcases a with ⟨i, c⟩ | c
    · simp only [NW0, thetaW0, Arow, Orow, crd_inl, hκ, nd, hr]
      by_cases hc : c = t
      · subst hc
        by_cases hi : (i : ℕ) = 0
        · have hi' : i = 0 := Fin.ext hi
          subst hi'
          simp only [if_true, one_mul, Fin.val_zero]
          ring
        · have : ¬ (Sum.inl (i, c) : Idx k v 0) = Sum.inl (0, c) := by
            intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hi (by rw [h.1]; rfl)
          simp [hi, this]
      · have : ¬ (Sum.inl (i, c) : Idx k v 0) = Sum.inl (0, t) := by
          intro h; simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact hc h.2
        simp [hc, this]
    · exact absurd c.2 (by omega)
  -- 前向き：区間 `j < S` は零
  have hzero : ∀ (j : ℕ) (hj : j < S) (a : Idx k v 0), Z (⟨j, by omega⟩, a) = 0 := by
    intro j
    induction j with
    | zero =>
      intro hS a
      have := fib_zero hv α hα hα0 αs hαs hαs0 (crd hv a) (fun a => Z (0, a)) 0 (k + 1)
        (by rw [hcard]) (fun i _ hi => by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact h0 _
          · exact h1 0 i _ hi0 (by rw [show ((0 : Fin (S + 1)) : ℕ) = 0 from rfl, hb 0 hS]; omega))
        ⟨a, rfl⟩
      exact this
    | succ j ih =>
      intro hS a
      have hin : ∀ c, ∑ a, Z (⟨j + 1, by omega⟩, a) * Arow hv α αs 0 c a = 0 := by
        intro c
        have := h2 ⟨j, by omega⟩ c
        have e1 : (Fin.succ (⟨j, by omega⟩ : Fin S) : Fin (S + 1)) = ⟨j + 1, by omega⟩ := rfl
        rw [e1] at this
        rw [this]
        refine sum_eq_zero (fun a _ => ?_)
        have := ih (by omega) a
        simp only [Fin.castSucc_mk] at this ⊢
        rw [this, zero_mul]
      have := fib_zero hv α hα hα0 αs hαs hαs0 (crd hv a) (fun a => Z (⟨j + 1, by omega⟩, a)) 0 (k + 1)
        (by rw [hcard]) (fun i _ hi => by
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · exact hin _
          · exact h1 ⟨j + 1, by omega⟩ i _ hi0 (by rw [hb (j + 1) hS]; omega))
        ⟨a, rfl⟩
      exact this
  have hzero' : ∀ j : Fin (S + 1), (j : ℕ) < S → ∀ a, Z (j, a) = 0 := fun j hj a => by
    have := hzero j hj a; simpa using this
  -- 最後の区間の入力は零
  have hlastin : ∀ c, ∑ a, Z (Fin.last S, a) * Arow hv α αs 0 c a = 0 := by
    intro c
    rcases Nat.eq_zero_or_pos S with hS | hS
    · have := h0 c
      have e : (Fin.last S) = 0 := Fin.ext (by simp [hS])
      rw [e]; exact this
    · obtain ⟨S', rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
      have := h2 (Fin.last S') c
      rw [show (Fin.last S').succ = Fin.last (S' + 1) from rfl] at this
      rw [this]
      refine sum_eq_zero (fun a _ => ?_)
      rw [hzero' _ (by simp) a, zero_mul]
  refine ⟨h0, h1, fun j c => ?_, fun c => ?_⟩
  · -- つなぎ：両辺とも零
    rw [sum_Orow, hzero' _ (by simp) _, mul_zero]
    by_cases hj : (j : ℕ) + 1 < S
    · refine sum_eq_zero (fun a _ => ?_)
      rw [hzero' _ (by simpa using hj) a, zero_mul]
    · have : j.succ = Fin.last S := Fin.ext (by simp; omega)
      rw [this]; exact hlastin c
  · -- 末端：`A_{b_S}` の行は零なので `C₀` の行も零
    have hA0 : ∑ a, Z (Fin.last S, a) * Arow hv α αs (b S) c a = 0 := by
      rcases Nat.eq_zero_or_pos (b S) with hbS | hbS
      · rw [hbS]; exact hlastin c
      · exact h1 (Fin.last S) (b S) c hbS le_rfl
    have := h3 c
    have hs := hsplit (Fin.last S) c
    rw [Fin.val_last] at hs
    rw [hs, hA0, zero_add] at this
    exact this

end RectangularH3.DuetU2
end

/- DuetU2.Arith85S -/
section
/-!
# 第8.39節の整数計算（P < 2l）

`P = l + v`（`0 < v < l`）、`l = k v + w`、`n = d + 1`、`K = n + s`、`S = s - 1`。区間の長さ
`b_j = ⌊(j+1) l / v⌋ - ⌊j l / v⌋`（`j < S`）、`b_S = d - ⌊S l / v⌋`。
* `bseq_lt`：`b_j = k + [u_j + w ≥ v]`、`u_j = j w mod v`。
* `sum_bseq`：`Σ_{j ≤ S} b_j = d`。
* `B0_eq`：`u_S + l - (b_S + 1) v = K l - P n`（自然数の引き算、論文の `(u + l - (r+1)v)_+ = (Kl - Pn)_+`）。
-/

namespace RectangularH3.DuetU2

open Finset

/- 区間の長さ。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def bseq (l v d S : ℕ) (j : ℕ) : ℕ := if j < S then (j + 1) * l / v - j * l / v else d - S * l / v

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem add_div_split {a w v : ℕ} (hv : 0 < v) (hw : w < v) :
    (a + w) / v = a / v + if v ≤ a % v + w then 1 else 0 := by
  have h1 : a + w = (a % v + w) + v * (a / v) := by have := Nat.mod_add_div a v; omega
  rw [h1, Nat.add_mul_div_left _ _ hv]
  have hlt : a % v < v := Nat.mod_lt _ hv
  split_ifs with h
  · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; ring
  · rw [Nat.div_eq_of_lt (by omega)]; ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mul_div_l {j k v w : ℕ} (hv : 0 < v) : j * (k * v + w) / v = j * k + j * w / v := by
  rw [show j * (k * v + w) = j * w + v * (j * k) by ring, Nat.add_mul_div_left _ _ hv]; ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem bseq_lt {l v d S j : ℕ} (hv : 0 < v) (hj : j < S) :
    bseq l v d S j = l / v + if v ≤ j * (l % v) % v + l % v then 1 else 0 := by
  have hl : l = l / v * v + l % v := by rw [mul_comm]; exact (Nat.div_add_mod l v).symm
  have hw : l % v < v := Nat.mod_lt _ hv
  have e1 : (j + 1) * l / v = (j + 1) * (l / v) + (j * (l % v) / v +
      if v ≤ j * (l % v) % v + l % v then 1 else 0) := by
    conv_lhs => rw [hl]
    rw [mul_div_l hv, show (j + 1) * (l % v) = j * (l % v) + l % v by ring, add_div_split hv hw]
  have e2 : j * l / v = j * (l / v) + j * (l % v) / v := by
    conv_lhs => rw [hl]
    rw [mul_div_l hv]
  have e3 : (j + 1) * (l / v) = j * (l / v) + l / v := by ring
  unfold bseq
  rw [if_pos hj, e1, e2, e3]
  generalize l / v = q
  generalize (if v ≤ j * (l % v) % v + l % v then 1 else 0) = I
  generalize j * (l % v) / v = r
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem u_succ (v w j : ℕ) : (j + 1) * w % v = (j * w % v + w) % v := by
  rw [show (j + 1) * w = j * w + w by ring, Nat.add_mod, Nat.add_mod (j * w % v) w v, Nat.mod_mod]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_bseq_lt (l v d S : ℕ) :
    ∀ m, m ≤ S → ∑ j ∈ range m, bseq l v d S j = m * l / v := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [sum_range_succ, ih (by omega)]
    unfold bseq
    rw [if_pos (by omega)]
    have : m * l / v ≤ (m + 1) * l / v := Nat.div_le_div_right (by nlinarith)
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sum_bseq (l v d S : ℕ) (hd : S * l / v ≤ d) :
    ∑ j ∈ range (S + 1), bseq l v d S j = d := by
  rw [sum_range_succ, sum_bseq_lt l v d S S le_rfl]
  unfold bseq
  rw [if_neg (lt_irrefl _)]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem startP_bseq (l v d S : ℕ) (hd : S * l / v ≤ d) :
    startP (bseq l v d S) S + bseq l v d S S = d + S := by
  have := sum_bseq l v d S hd
  rw [sum_range_succ] at this
  unfold startP
  rw [sum_add_distrib]
  simp; omega

/- **`B₀ = (Kl - Pn)_+`。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem B0_eq (l v d S : ℕ) (hd : S * l / v ≤ d) :
    S * (l % v) % v + l - (bseq l v d S S + 1) * v = (d + 1 + S + 1) * l - (l + v) * (d + 1) := by
  unfold bseq
  rw [if_neg (lt_irrefl _)]
  set f := S * l / v with hf
  have hfv : f * v + S * (l % v) % v = S * l := by
    have h1 := Nat.div_add_mod (S * l) v
    have h2 : S * l % v = S * (l % v) % v := by
      rw [Nat.mul_mod S l v, Nat.mul_mod S (l % v) v, Nat.mod_mod]
    rw [hf, ← h2, mul_comm]; exact h1
  have hA : (d - f + 1) * v + f * v = d * v + v := by
    rw [← add_mul, show d - f + 1 + f = d + 1 by omega, add_mul, one_mul]
  have hB : (d + 1 + S + 1) * l = d * l + S * l + 2 * l := by ring
  have hC : (l + v) * (d + 1) = d * l + l + d * v + v := by ring
  omega

/- `K ≤ ⌈Pn/l⌉` なら `⌊S l / v⌋ ≤ d`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem floor_le_d {l v d K : ℕ} (hl : 0 < l) (hv : 0 < v) (hnK : d + 1 < K)
    (hK : K ≤ ((l + v) * (d + 1) + l - 1) / l) : (K - (d + 1) - 1) * l / v ≤ d := by
  rw [Nat.le_div_iff_mul_le hl] at hK
  suffices h : (K - (d + 1) - 1) * l < (d + 1) * v from
    Nat.lt_add_one_iff.mp ((Nat.div_lt_iff_lt_mul hv).mpr h)
  have hexp : (K - (d + 1) - 1) * l + (d + 1) * l + l = K * l := by
    rw [← add_mul, ← add_one_mul]; congr 1; omega
  have hC : (l + v) * (d + 1) = (d + 1) * l + (d + 1) * v := by ring
  omega

end RectangularH3.DuetU2
end

/- DuetU2.Lemma85Small -/
section
/-!
# 補題8.5 第二主張：P < 2l の場合（第8.39〜8.43節）

`lemma85_small`：`l < P < 2l`、`n = d + 1 < K`、(70) `min(K, ⌈Pn/l⌉) + 3 ≤ p` なら、
相異なる傾き `s`、速度、係数 `Y`、第三ベクトル `z`、`d` 次元の係数空間 `W` を選んで
(69) の族の張る次元を `min(Pn, Kl)` 以上にできる。

組み立て：`v = P - l`、`l = kv + w`、`K` を `min(K, ⌈Pn/l⌉)` に下げ（`family69_pad` で戻す）、
`s = K - n` 個の区間に長さ `b_j` を与える（`Arith85S`）。固有基底の (72) の評価（`w > 0` は
`eigen72_bound`、`w = 0` は `w0_bound`）を `Fin P` に付け替え（`eigen_fin`）、`ker N_e` の
`l` 個の独立なベクトルを第三ベクトルにして（`exists_zeta`）`small_core` を適用する。
-/

namespace RectangularH3.DuetU2

open Finset Polynomial Module Submodule

/- `ker N` の `l` 個の独立なベクトル。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_zeta {P v l : ℕ} (Ne : Fin v → Fin P → ℂ) (hlP : l + v ≤ P) :
    ∃ ζ : Fin P → Fin l → ℂ, (∀ m c, ∑ h, Ne c h * ζ h m = 0) ∧
      (∀ y : Fin l → ℂ, (∀ h, ∑ m, ζ h m * y m = 0) → y = 0) := by
  classical
  let L : (Fin P → ℂ) →ₗ[ℂ] (Fin v → ℂ) := Matrix.mulVecLin (Matrix.of fun c h => Ne c h)
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hr : finrank ℂ (LinearMap.range L) ≤ v := by
    have := Submodule.finrank_le (LinearMap.range L); simpa using this
  simp only [finrank_fin_fun] at hrk
  have hle : l ≤ finrank ℂ (LinearMap.ker L) := by omega
  set bK := Module.finBasis ℂ (LinearMap.ker L)
  let vec : Fin l → (Fin P → ℂ) := fun m => (bK (Fin.castLE hle m) : Fin P → ℂ)
  refine ⟨fun h m => vec m h, fun m c => ?_, fun y hy => ?_⟩
  · have hm := (bK (Fin.castLE hle m)).2
    rw [LinearMap.mem_ker] at hm
    exact congrFun hm c
  · have hli : LinearIndependent ℂ (fun m : Fin l => bK (Fin.castLE hle m)) :=
      bK.linearIndependent.comp _ (Fin.castLE_injective hle)
    rw [Fintype.linearIndependent_iff] at hli
    funext m
    refine hli y (Subtype.ext ?_) m
    funext h
    have := hy h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply]
    rw [← this]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)

/- 第二座標を `K' ≤ K` から `K` に零で延ばしても族の階数は下がらない。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem family69_pad {p P K' K l : ℕ} (hp : p ≤ P) (hK : K' ≤ K) (s vv cc : Fin P → ℂ)
    (Y : Fin P → Fin K' → ℂ) (z : Fin P → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ)) :
    finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) ≤
      finrank ℂ (span ℂ (family69 (Kd := K) hp s vv cc
        (fun h (r : Fin K) => if hr : (r : ℕ) < K' then Y h ⟨r, hr⟩ else 0) z W)) := by
  classical
  let padv : (Fin K' → ℂ) →ₗ[ℂ] (Fin K → ℂ) :=
    { toFun := fun y r => if hr : (r : ℕ) < K' then y ⟨r, hr⟩ else 0
      map_add' := fun a c => by
        funext r; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a c => by
        funext r; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  let L : (Fin K' → Fin l → ℂ) →ₗ[ℂ] (Fin K → Fin l → ℂ) :=
    { toFun := fun T r m => if hr : (r : ℕ) < K' then T ⟨r, hr⟩ m else 0
      map_add' := fun a c => by
        funext r m; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a c => by
        funext r m; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hL : Function.Injective L := by
    intro T T' h
    funext r m
    have := congrFun (congrFun h ⟨r, by omega⟩) m
    simpa [L, r.2] using this
  have hLt : ∀ y zz, L (tensor y zz) = tensor (padv y) zz := by
    intro y zz; funext r m; simp only [L, padv, LinearMap.coe_mk, AddHom.coe_mk, tensor]
    split_ifs <;> simp
  have hsub : L '' family69 hp s vv cc Y z W ⊆ family69 (Kd := K) hp s vv cc
      (fun h (r : Fin K) => if hr : (r : ℕ) < K' then Y h ⟨r, hr⟩ else 0) z W := by
    rintro _ ⟨T, hT, rfl⟩
    rcases hT with ⟨h, rfl⟩ | ⟨h, w, hw, rfl⟩
    · exact Or.inl ⟨h, by rw [hLt]; rfl⟩
    · refine Or.inr ⟨h, w, hw, ?_⟩
      rw [hLt, map_sum]
      simp only [map_smul]
      rfl
  calc finrank ℂ (span ℂ (family69 hp s vv cc Y z W))
      = finrank ℂ ((span ℂ (family69 hp s vv cc Y z W)).map L) :=
        (Submodule.equivMapOfInjective L hL _).finrank_eq
    _ = finrank ℂ (span ℂ (L '' family69 hp s vv cc Y z W)) := by rw [Submodule.span_image]
    _ ≤ _ := Submodule.finrank_mono (span_mono hsub)

/- 固有基底の (72) の評価を `Fin P` に付け替える。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eigen_fin {k v w P : ℕ} (hk : 1 ≤ k) (hw : w < v) (hP : (k + 1) * v + w = P)
    (S : ℕ) (b u : ℕ → ℕ) (hu0 : u 0 = 0) (hus : ∀ j, u (j + 1) = (u j + w) % v)
    (hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0) :
    ∃ (θ lam : Fin P → ℂ) (Ne : Fin v → Fin P → ℂ), (∀ h, θ h ^ 3 = 1) ∧ (∀ h, lam h ≠ 0) ∧
      finrank ℂ (Sol72 S (fun i c h => Ne c h * lam h ^ i)
        (fun j c h => Ne c h * θ h * lam h ^ b j) b) ≤ u S + (k * v + w) - (b S + 1) * v := by
  classical
  have hv : 0 < v := by omega
  have hcard : Fintype.card (Idx k v w) = P := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; rw [← hP]
  let e : Fin P ≃ Idx k v w := (Fintype.equivFinOfCardEq hcard).symm
  let α : Fin (k + 1) → ℂ := fun i => (((i : ℕ) + 1 : ℕ) : ℂ)
  have hα : Function.Injective α := fun i j h => by
    have h' : (((i : ℕ) + 1 : ℕ) : ℂ) = (((j : ℕ) + 1 : ℕ) : ℂ) := h
    have : (i : ℕ) + 1 = (j : ℕ) + 1 := by exact_mod_cast h'
    exact Fin.ext (by omega)
  have hα0 : ∀ i, α i ≠ 0 := fun i => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let αs : ℂ := ((k + 2 : ℕ) : ℂ)
  have hαs : ∀ i, α i ≠ αs := fun i h => by
    have h' : (((i : ℕ) + 1 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) := h
    have : (i : ℕ) + 1 = k + 2 := by exact_mod_cast h'
    have := i.2; omega
  have hαs0 : αs ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · -- `w = 0`
    have hult : ∀ j, u j < v := by
      intro j; cases j with
      | zero => rw [hu0]; omega
      | succ j => rw [hus]; exact Nat.mod_lt _ hv
    have hbk : ∀ j, j < S → b j = k := fun j hj => by
      rw [hb j hj, if_neg (by have := hult j; omega)]; rfl
    refine ⟨fun h => thetaW0 ω (e h), fun h => nd α αs (e h), fun c h => NW0 hv c (e h),
      fun h => ?_, fun h => nd_ne_zero α hα0 αs hαs0 _, ?_⟩
    · show thetaW0 ω (e h) ^ 3 = 1
      generalize e h = a
      rcases a with ⟨i, c⟩ | c
      · simp only [thetaW0]
        split_ifs
        · exact hω.pow_eq_one
        · simp
      · exact c.elim0
    · refine le_trans (le_of_eq (finrank_sol72_reindex e
        (fun i c a => NW0 hv c a * nd α αs a ^ i)
        (fun j c a => NW0 hv c a * thetaW0 ω a * nd α αs a ^ b j) b)) ?_
      refine (w0_bound hv α hα hα0 αs hαs hαs0 ω (hω.ne_one (by norm_num)) S b hbk).trans ?_
      omega
  · -- `w > 0`
    obtain ⟨η, -, -, hbd⟩ := eigen72_bound hw α hα hα0 αs hαs hαs0 (gamC hk hw) (DeltaC hk hw ω)
      (pathCond_scI hk hw hw0 ω hω) S b u hu0 hus hb ∅
    refine ⟨fun h => DeltaC hk hw ω (e h), fun h => nd α αs (e h),
      fun c h => Ne hw (gamC hk hw) (DeltaC hk hw ω) η c (e h),
      fun h => DeltaC_cube hk hw ω hω _, fun h => nd_ne_zero α hα0 αs hαs0 _, ?_⟩
    exact le_trans (le_of_eq (finrank_sol72_reindex e
      (fun i c a => Ne hw (gamC hk hw) (DeltaC hk hw ω) η c a * nd α αs a ^ i)
      (fun j c a => Ne hw (gamC hk hw) (DeltaC hk hw ω) η c a * DeltaC hk hw ω a * nd α αs a ^ b j)
      b)) hbd

/- 天井の性質。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem le_ceil_mul (x l : ℕ) (hl : 0 < l) : x ≤ (x + l - 1) / l * l := by
  have h1 := Nat.div_add_mod (x + l - 1) l
  have h2 := Nat.mod_lt (x + l - 1) hl
  rw [mul_comm]; omega

/- **補題8.5 第二主張、P < 2l の場合。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lemma85_small {p P K l d : ℕ} (hp : p ≤ P) (hlP : l < P) (h2l : P < 2 * l)
    (hnK : d + 1 < K) (h70 : min K ((P * (d + 1) + l - 1) / l) + 3 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  classical
  have hl : 0 < l := by omega
  set v := P - l with hvdef
  have hv : 0 < v := by omega
  have hvl : v < l := by omega
  have hPlv : P = l + v := by omega
  set k := l / v with hkdef
  set w := l % v with hwdef
  have hlkw : l = k * v + w := by rw [hkdef, hwdef, mul_comm]; exact (Nat.div_add_mod l v).symm
  have hk : 1 ≤ k := by rw [hkdef]; exact (Nat.le_div_iff_mul_le hv).mpr (by omega)
  have hw : w < v := Nat.mod_lt _ hv
  -- K を下げる
  set Kc := (P * (d + 1) + l - 1) / l with hKc
  set K' := min K Kc with hK'
  have hKc_gt : d + 1 < Kc := by
    have h1 : (d + 1 + 1) * l ≤ P * (d + 1) + l - 1 := by
      have : (l + 1) * (d + 1) ≤ P * (d + 1) := Nat.mul_le_mul_right _ (by omega)
      have e : (d + 1 + 1) * l = l * (d + 1) + l := by ring
      have e2 : (l + 1) * (d + 1) = l * (d + 1) + (d + 1) := by ring
      omega
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hl).mpr h1)
  have hnK' : d + 1 < K' := lt_min hnK hKc_gt
  have hK'le : K' ≤ K := min_le_left _ _
  set S := K' - (d + 1) - 1 with hSdef
  have hd : S * l / v ≤ d := by
    have := floor_le_d (l := l) (v := v) (d := d) (K := K') hl hv hnK'
      (by rw [← hPlv]; exact min_le_right _ _)
    exact this
  set b := bseq l v d S with hbdef
  set u : ℕ → ℕ := fun j => j * w % v with hudef
  have hu0 : u 0 = 0 := by simp [hudef]
  have hus : ∀ j, u (j + 1) = (u j + w) % v := fun j => u_succ v w j
  have hb : ∀ j, j < S → b j = k + if v ≤ u j + w then 1 else 0 := fun j hj => bseq_lt hv hj
  have hbpos : ∀ j, j < S → 1 ≤ b j := fun j hj => by rw [hb j hj]; exact Nat.le_add_right_of_le hk
  obtain ⟨θ, lam, Ne, hθ, hlam, hB0⟩ := eigen_fin (P := P) hk hw (by rw [hPlv, hlkw]; ring) S b u hu0 hus hb
  obtain ⟨ζ, hζU, hζli⟩ := exists_zeta (l := l) Ne (by omega)
  set o := if S = 0 ∨ 1 ≤ b S then 2 else 3 with hodef
  have ho : (o = 2 ∧ (S = 0 ∨ 1 ≤ b S)) ∨ (o = 3 ∧ b S = 0 ∧ 1 ≤ S) := by
    by_cases hc : S = 0 ∨ 1 ≤ b S
    · left; exact ⟨by simp [hodef, hc], hc⟩
    · right; push Not at hc; exact ⟨by simp [hodef, hc.1, hc.2], by omega, by omega⟩
  have hstart := startP_bseq l v d S hd
  have hKeq : K' = startP b S + b S + 2 := by rw [hstart]; omega
  have hKp : K' + 3 ≤ p := h70
  obtain ⟨s, vv, cc, Y, z, W, hs, hW, hrank⟩ := small_core hp hKeq hKp hbpos ho hθ hlam Ne hζU hζli
    _ hB0
  -- 係数空間の次元は d
  have hWd : cntP b S (Qm b S o) = d := by
    have hsum := sum_bseq l v d S hd
    rw [sum_range_succ] at hsum
    simp only [← hbdef] at hsum
    rcases ho with ⟨ho2, -⟩ | ⟨ho3, hb0, hS1⟩
    · rw [Qm, ho2, show startP b S + b S + 2 - 2 = startP b S + b S by omega,
        cntP_start S le_rfl (b S) le_rfl]
      exact hsum
    · obtain ⟨S', hS'⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
      have e1 : startP b S + b S + 2 - o = startP b S' + b S' := by
        rw [ho3, hb0, hS', startP_succ]; omega
      rw [Qm, e1, cntP_start S' (by omega) (b S') le_rfl, ← sum_range_succ, ← hS']
      rw [hb0] at hsum; omega
  -- B₀ = K' l - P n
  have hB0eq : u S + (k * v + w) - (b S + 1) * v = K' * l - P * (d + 1) := by
    have e1 : u S = S * (l % v) % v := rfl
    have e2 : k * v + w = l := hlkw.symm
    have e3 : K' = d + 1 + S + 1 := by omega
    rw [e1, e2, e3, hPlv]
    exact B0_eq l v d S hd
  rw [hB0eq] at hrank
  have hmin : min (K' * l) (P * (d + 1)) ≤ K' * l - (K' * l - P * (d + 1)) := by omega
  refine ⟨s, vv, cc, fun h (r : Fin K) => if hr : (r : ℕ) < K' then Y h ⟨r, hr⟩ else 0, z, W, hs,
    by rw [hW, hWd], ?_⟩
  refine le_trans ?_ (family69_pad hp hK'le s vv cc Y z W)
  refine le_trans ?_ (hmin.trans hrank)
  -- `min (Pn) (Kl) ≤ min (K' l) (Pn)`
  rcases le_total K Kc with hKK | hKK
  · have : K' = K := min_eq_left hKK
    rw [this, min_comm]
  · have hK'c : K' = Kc := min_eq_right hKK
    have hceil : P * (d + 1) ≤ Kc * l := le_ceil_mul _ _ hl
    rw [hK'c]
    have : P * (d + 1) ≤ K * l := hceil.trans (Nat.mul_le_mul_right _ hKK)
    omega

end RectangularH3.DuetU2
end

/- DuetU2.Lemma85Large -/
section
/-!
# 補題8.5 の第二主張（P ≥ 2l の場合）

第24版第8.38節：`P ≥ 2l` で `p ≥ min(K, ⌈Pn/l⌉) + 3` なら (69) の列族の一般の階数は
`min(Pn, Kl)`。ここでは下界（具体的な点で張る空間の次元が `min(Pn, Kl)` 以上）を、
仮定 `p ≥ min(K, ⌈Pn/l⌉) + 2` の下で示す（論文の (70) より 1 弱い仮定で足りる）。
`P ≤ l` や `K ≤ n` の制限、追加点が高々一つという制限も不要。上界 `min(Pn, Kl)` は
列の本数と空間の次元から明らか。

* 傾き `s_h`：第8.26節の `J(T)` の行列式の根（`exists_good_beta`）。第三ベクトル：その左核。
* 速度 `v_h = s_h^u`、対角の比は微分値 `u s_h^{u-1}`。
* `W`：差商区間の末尾の指数での係数抽出 `w_{a_m}` に、未使用の指数のものを足して `d` 本。
* 区間の数 `nI = min(n, ⌈Kl/P⌉)`。
-/

namespace RectangularH3.DuetU2

open Polynomial Finset Matrix Module Submodule

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lemma85_large {p P K l d : ℕ} (hp : p ≤ P) (hdp : d + 1 ≤ p) (hl : 0 < l)
    (h2l : 2 * l ≤ P) (h70 : min K ((P * (d + 1) + l - 1) / l) + 2 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  classical
  -- 退化した場合
  by_cases hK : K = 0
  · subst hK
    obtain ⟨s, vv, cc, Y, z, W, hs, -, hW, -, -⟩ := lemma85_first_lower (F := ℂ) (Kd := 0) (l := l)
      hp hdp
    exact ⟨s, vv, cc, Y, z, W, hs, hW, by simp⟩
  -- P = q l + v
  obtain ⟨q, v, hv, rfl⟩ : ∃ q v, v < l ∧ P = q * l + v :=
    ⟨P / l, P % l, Nat.mod_lt _ hl, by rw [mul_comm]; exact (Nat.div_add_mod P l).symm⟩
  have hq : 2 ≤ q := by
    by_contra h
    have : q * l ≤ 1 * l := Nat.mul_le_mul_right l (by omega)
    omega
  set P := q * l + v with hPdef
  have hP : 0 < P := by
    have : 2 * l ≤ q * l := Nat.mul_le_mul_right l hq
    omega
  have hKl : 1 ≤ K * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hK (by omega))
  -- 区間の数
  set c := (K * l + P - 1) / P with hcdef
  have hc1 : c * P ≤ K * l + P - 1 := Nat.div_mul_le_self _ _
  have hc2 : K * l ≤ c * P := by
    have h1 := Nat.div_add_mod (K * l + P - 1) P
    have h2 := Nat.mod_lt (K * l + P - 1) hP
    rw [← hcdef] at h1
    have h3 : P * c = c * P := Nat.mul_comm _ _
    omega
  have hcpos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, zero_mul] at hc2; omega
    · exact h
  set nI := min (d + 1) c with hnIdef
  have hnI : 1 ≤ nI := le_min (by omega) hcpos
  have hnIc : nI ≤ c := min_le_right _ _
  have hnId : nI ≤ d + 1 := min_le_left _ _
  have hnIK : (nI - 1) * P < K * l := by
    have h1 : (nI - 1) * P ≤ (c - 1) * P := Nat.mul_le_mul_right P (by omega)
    have h2 : (c - 1) * P = c * P - P := Nat.sub_one_mul c P
    omega
  have hbud : min K ((nI * P + l - 1) / l) + 2 ≤ p := by
    have h1 : nI * P ≤ P * (d + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left P hnId
    have h2 : (nI * P + l - 1) / l ≤ (P * (d + 1) + l - 1) / l := Nat.div_le_div_right (by omega)
    have h3 : min K ((nI * P + l - 1) / l) ≤ min K ((P * (d + 1) + l - 1) / l) :=
      min_le_min le_rfl h2
    omega
  -- J(T) の根と左核
  have he : ∀ j : Fin l, 1 ≤ stripExp l v q j := by
    intro j; unfold stripExp; split_ifs <;> omega
  obtain ⟨β, hβ, U, hU, c0, hc0, hdet, ζU, hζ, hker⟩ :=
    exists_good_beta (shiftPerm l v hv) (stripExp l v q) he
  rw [sum_stripExp hv] at hU
  let σ : Fin P ≃ U := (U.equivFin.trans (finCongr hU)).symm
  let t : Fin P → ℂ := fun h => (σ h : ℂ)
  have ht : Function.Injective t := fun a b hab => σ.injective (Subtype.ext hab)
  have hdet' : (Jmat l v q hv β).det = C c0 * ∏ h, (Polynomial.X - C (t h)) := by
    rw [Jmat, hdet]
    congr 1
    exact (Fintype.prod_equiv σ _ _ (fun h => rfl)).symm
  have ht0 : ∀ h, t h ≠ 0 := by
    intro h0 hz
    have h1 : ((Jmat l v q hv β).det).eval 0 = 1 := by
      have := (Polynomial.evalRingHom (0 : ℂ)).map_det (Jmat l v q hv β)
      rw [coe_evalRingHom] at this
      rw [this]
      have hm : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix (Jmat l v q hv β) = 1 := by
        rw [RingHom.mapMatrix_apply, coe_evalRingHom]
        exact strip_eval_zero _ β _ he
      rw [hm, det_one]
    rw [hdet', eval_mul, eval_prod, prod_eq_zero (mem_univ h0) (by simp [hz])] at h1
    simp at h1
  obtain ⟨s, vv, cc, Y, z, W, hs, hW, hrank⟩ := large_core (K := K) (d := d) hv hq hp hnI hnIK hbud
    (by omega) (by omega) β hβ t ht ht0 c0 hc0 hdet' (fun h => ζU (σ h)) (fun h => hζ (σ h))
    (fun h x hx => hker (σ h) x hx)
  refine ⟨s, vv, cc, Y, z, W, hs, hW, le_trans ?_ hrank⟩
  rcases le_total (d + 1) c with h | h
  · have : nI = d + 1 := min_eq_left h
    rw [this, mul_comm, min_comm]
  · have : nI = c := min_eq_right h
    rw [this]
    exact le_min (min_le_right _ _) (le_trans (min_le_right _ _) hc2)

end RectangularH3.DuetU2
end

/- DuetU2.Lemma85 -/
section
/-!
# 補題8.5 第二主張（第8.37〜8.43節）

`l < P`、`n = d + 1 < K`、(70) `min(K, ⌈Pn/l⌉) + 3 ≤ p` なら、(69) の族の張る次元を
`min(Pn, Kl)`（一般の階数の上界）にできる。`P ≥ 2l` は `lemma85_large`、`P < 2l` は `lemma85_small`。
-/

namespace RectangularH3.DuetU2

open Module Submodule

/- **補題8.5 第二主張。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lemma85_second {p P K l d : ℕ} (hp : p ≤ P) (hl : 0 < l) (hlP : l < P) (hnK : d + 1 < K)
    (h70 : min K ((P * (d + 1) + l - 1) / l) + 3 ≤ p) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin p → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      min (P * (d + 1)) (K * l) ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y z W)) := by
  by_cases h2l : 2 * l ≤ P
  · have hKc : d + 1 < (P * (d + 1) + l - 1) / l := by
      have h1 : (d + 1 + 1) * l ≤ P * (d + 1) + l - 1 := by
        have : (l + 1) * (d + 1) ≤ P * (d + 1) := Nat.mul_le_mul_right _ (by omega)
        have e : (d + 1 + 1) * l = l * (d + 1) + l := by ring
        have e2 : (l + 1) * (d + 1) = l * (d + 1) + (d + 1) := by ring
        omega
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hl).mpr h1)
    have hm := lt_min hnK hKc
    exact lemma85_large hp (by omega) hl h2l (by omega)
  · exact lemma85_small hp hlP (by omega) hnK h70

end RectangularH3.DuetU2
end

/- DuetU2.GroupEmbed -/
section
/-!
# 補題8.5 の列族を受け手の商に埋め込む

受け手 `g` の商（`recv_of_quot` の `hspan`）では、通常列 `P y_t ⊗ Q z_t` と
`J` の列 `P jvec(u, w) ⊗ Q z_u`（`dst u = g`、`w ∈ W_u`）を使う。同じ番号・同じ `lc` をもつ `P` 点の組 `e` が

* `uo (e h) = s h`、`vsc (e h) = vv h`、`P y_{e h} = Y h`、`Q z_{e h} = ζ h`、
* 各点に通常列がこの受け手に送られ、
* 補題8.5 の係数空間 `W ⊆ ℂ^p` の元を組の最初の `p` 点に置いた係数がどの `W_{e h}` にも入る

なら、補題8.5 の列族 (69) の張る空間は受け手の列の張る空間に含まれる（`group_embed`）。
`J` の列には対角項がないが、その差は通常列 `Y_h ⊗ ζ_h` の倍なので吸収される。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

/- 組の最初の `p` 点に係数を置く。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def wext {p Pn : ℕ} (hp : p ≤ Pn) (e : Fin Pn → ι) (w0 : Fin p → ℂ) : ι → ℂ :=
  fun t => ∑ j : Fin p, if e (Fin.castLE hp j) = t then w0 j else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wext_mem {p Pn : ℕ} (hp : p ≤ Pn) (e : Fin Pn → ι) : wext hp e (0 : Fin p → ℂ) = 0 := by
  funext t; simp [wext]

/- 受け手の商での `J` の列の第二因子。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem P_jvec_group {k p Pn : ℕ} (hp : p ≤ Pn) (lc uo vsc : ι → ℂ) (y : ι → Fin b → ℂ)
    (Pm : Matrix (Fin k) (Fin b) ℂ) (e : Fin Pn → ι) (he : Function.Injective e)
    (s vv : Fin Pn → ℂ) (Y : Fin Pn → Fin k → ℂ)
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, Pm.mulVec (y (e h)) = Y h) (w0 : Fin p → ℂ) (h : Fin Pn) :
    Pm.mulVec (jvec lc uo vsc y (e h) (wext hp e w0)) =
      ∑ j : Fin p, (if Fin.castLE hp j = h then 0 else
        w0 j * ((vv (Fin.castLE hp j) - vv h) / (s (Fin.castLE hp j) - s h))) • Y (Fin.castLE hp j) := by
  classical
  simp only [jvec, Matrix.mulVec_sum, Matrix.mulVec_smul, wext]
  have e1 : ∀ t : ι, (if t ≠ e h ∧ lc t = lc (e h) then
      (∑ j : Fin p, if e (Fin.castLE hp j) = t then w0 j else 0) * ((vsc t - vsc (e h)) / (uo t - uo (e h)))
      else 0) • Pm.mulVec (y t) =
      ∑ j : Fin p, if e (Fin.castLE hp j) = t then
        (if t ≠ e h ∧ lc t = lc (e h) then w0 j * ((vsc t - vsc (e h)) / (uo t - uo (e h))) else 0) •
          Pm.mulVec (y t) else 0 := by
    intro t
    split_ifs with hA
    · rw [sum_mul, sum_smul]
      refine sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    · simp
  rw [sum_congr rfl (fun t _ => e1 t), sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_ite_eq]
  simp only [mem_univ, if_true, hY, hs, hv]
  congr 1
  have hiff : (e (Fin.castLE hp j) ≠ e h ∧ lc (e (Fin.castLE hp j)) = lc (e h)) ↔ ¬ Fin.castLE hp j = h :=
    ⟨fun hh => fun h' => hh.1 (by rw [h']), fun hh => ⟨fun h' => hh (he h'), hlc _ _⟩⟩
  by_cases hj : Fin.castLE hp j = h
  · rw [if_pos hj, if_neg (fun hh => (hiff.mp hh) hj)]
  · rw [if_neg hj, if_pos (hiff.mpr hj)]

/- **補題8.5 の列族の埋め込み。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem group_embed {k l p Pn : ℕ} (hp : p ≤ Pn) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (Pm : Matrix (Fin k) (Fin b) ℂ) (Qm : Matrix (Fin l) (Fin c) ℂ)
    (e : Fin Pn → ι) (he : Function.Injective e)
    (s vv cc : Fin Pn → ℂ) (Y : Fin Pn → Fin k → ℂ) (ζ : Fin Pn → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, Pm.mulVec (y (e h)) = Y h) (hz : ∀ h, Qm.mulVec (z (e h)) = ζ h)
    (hd : ∀ h, dst (e h) = g) (ht3 : ∀ h, ∃ k', g3 k' = g ∧ t3i k' = e h)
    (hW : ∀ w0 ∈ W, ∀ h, wext hp e w0 ∈ Wsp (e h)) :
    span ℂ (family69 hp s vv cc Y ζ W) ≤
      span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
        {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))}) := by
  classical
  set R := ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
        {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))})
  have hT : ∀ h, tensor (Y h) (ζ h) ∈ span ℂ R := by
    intro h
    obtain ⟨k', hk, ht⟩ := ht3 h
    apply subset_span
    refine Or.inl ⟨k', hk, ?_⟩
    rw [ht, hY, hz]; rfl
  rw [span_le]
  rintro _ (⟨h, rfl⟩ | ⟨h, w0, hw0, rfl⟩)
  · exact hT h
  · have hJ : tens (Pm.mulVec (jvec lc uo vsc y (e h) (wext hp e w0))) (Qm.mulVec (z (e h))) ∈ span ℂ R :=
      subset_span (Or.inr ⟨e h, hd h, wext hp e w0, hW w0 hw0 h, rfl⟩)
    set cd : ℂ := ∑ j : Fin p, if Fin.castLE hp j = h then w0 j * cc h else 0
    have heq : tensor (∑ j : Fin p, (w0 j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (ζ h) =
        tens (Pm.mulVec (jvec lc uo vsc y (e h) (wext hp e w0))) (Qm.mulVec (z (e h))) +
          cd • tensor (Y h) (ζ h) := by
      rw [P_jvec_group hp lc uo vsc y Pm e he s vv Y hlc hs hv hY w0 h, hz]
      have hsplit : ∑ j : Fin p, (w0 j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j) =
          ∑ j : Fin p, (if Fin.castLE hp j = h then 0 else
            w0 j * ((vv (Fin.castLE hp j) - vv h) / (s (Fin.castLE hp j) - s h))) • Y (Fin.castLE hp j) +
            cd • Y h := by
        rw [show cd • Y h = ∑ j : Fin p, (if Fin.castLE hp j = h then w0 j * cc h else 0) • Y h from sum_smul,
          ← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        by_cases hj : Fin.castLE hp j = h
        · simp only [ratio, if_pos hj, zero_smul, zero_add]; rw [hj]
        · simp [ratio, hj]
      rw [hsplit]
      funext x1 x2
      simp [tensor, tens, add_mul, mul_assoc]
    rw [heq]
    exact add_mem hJ (smul_mem _ _ (hT h))

/- **一つの組からの下界。** 補題8.5 の第二主張と合わせて、受け手の列の張る空間の次元は
`min (P (d+1)) (K l)` 以上。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem group_lower {k l p Pn : ℕ} (hp : p ≤ Pn) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (Pm : Matrix (Fin k) (Fin b) ℂ) (Qm : Matrix (Fin l) (Fin c) ℂ)
    (e : Fin Pn → ι) (he : Function.Injective e)
    (s vv cc : Fin Pn → ℂ) (Y : Fin Pn → Fin k → ℂ) (ζ : Fin Pn → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, Pm.mulVec (y (e h)) = Y h) (hz : ∀ h, Qm.mulVec (z (e h)) = ζ h)
    (hd : ∀ h, dst (e h) = g) (ht3 : ∀ h, ∃ k', g3 k' = g ∧ t3i k' = e h)
    (hW : ∀ w0 ∈ W, ∀ h, wext hp e w0 ∈ Wsp (e h)) {m : ℕ}
    (hm : m ≤ finrank ℂ (span ℂ (family69 hp s vv cc Y ζ W))) :
    m ≤ finrank ℂ (span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
        {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))})) :=
  hm.trans (Submodule.finrank_mono (group_embed hp lc uo vsc dst y z Wsp t3i g3 g Pm Qm e he s vv cc Y ζ W
    hlc hs hv hY hz hd ht3 hW))

end RectangularH3.DuetU2
end

/- DuetU2.Fill -/
section
/-!
# 第8.44節「独立な列を補う手順」と系6.27

* `li_pick`（系6.27）：各 `span D_α` から独立なベクトルを選べるなら、`D_α` 自身からも選べる。
* `fill_slots`（補題8.9 の証明の核）：部分空間 `S` と、点ごとの候補集合 `D_α` について、
  全ての部分集合 `I` で `|I| ≤ dim((S + U(I))/S) + e` なら、各点から一つずつ選んだベクトルは
  `S` を法として `|A| - e` 次元以上を張る。論文の「一時的に補助空間を直和し、補題6.24 を適用して
  補助成分を捨てる」議論。
-/

namespace RectangularH3.DuetU2

open Module Submodule

variable {K : Type*} [Field K]

/- **系6.27。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem li_pick {V : Type*} [AddCommGroup V] [Module K V] {A : Type*} [Fintype A] [DecidableEq A]
    (D : A → Set V) (u : A → V) (hu : ∀ α, u α ∈ span K (D α)) (hli : LinearIndependent K u) :
    ∃ d : A → V, (∀ α, d α ∈ D α) ∧ LinearIndependent K d := by
  classical
  suffices h : ∀ T : Finset A, ∃ d : A → V, (∀ α ∈ T, d α ∈ D α) ∧ (∀ α ∉ T, d α = u α) ∧
      LinearIndependent K d by
    obtain ⟨d, h1, -, h3⟩ := h Finset.univ
    exact ⟨d, fun α => h1 α (Finset.mem_univ α), h3⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨u, by simp, fun _ _ => rfl, hli⟩
  | insert β T hβ ih =>
    obtain ⟨d, h1, h2, h3⟩ := ih
    let e := Equiv.optionSubtypeNe β
    -- `d` を `Option` の形に
    have hd : LinearIndependent K (fun o => Option.casesOn' o (d β) (fun a : {a // a ≠ β} => d a)) := by
      have := (linearIndependent_equiv e).mpr h3
      convert this using 1
      funext o; cases o <;> rfl
    obtain ⟨hdo, hdβ⟩ := linearIndependent_option'.mp hd
    -- `D β` の中に、他の張る空間に入らない元がある
    obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D β, x ∉ span K (Set.range fun a : {a // a ≠ β} => d a) := by
      by_contra! hall
      apply hdβ
      have : span K (D β) ≤ span K (Set.range fun a : {a // a ≠ β} => d a) := span_le.mpr hall
      rw [h2 β hβ]
      exact this (hu β)
    refine ⟨Function.update d β x, fun α hα => ?_, fun α hα => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hα with rfl | hα
      · simp [hxD]
      · have : α ≠ β := fun h => hβ (h ▸ hα)
        rw [Function.update_of_ne this]; exact h1 α hα
    · have : α ≠ β := fun h => hα (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne this]; exact h2 α (fun h => hα (Finset.mem_insert_of_mem h))
    · have hnew : LinearIndependent K
          (fun o => Option.casesOn' o x (fun a : {a // a ≠ β} => d a)) :=
        linearIndependent_option'.mpr ⟨hdo, hx⟩
      rw [← linearIndependent_equiv e]
      convert hnew using 1
      funext o
      cases o with
      | none => simp [e, Equiv.optionSubtypeNe]
      | some a => simp [e, Equiv.optionSubtypeNe, Function.update_of_ne a.2]

/- 互いに交わらない二つの部分空間の和の次元。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_sup_of_disjoint {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (X Y : Submodule K V) (h : Disjoint X Y) : finrank K ↥(X ⊔ Y) = finrank K X + finrank K Y := by
  have := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [h.eq_bot, finrank_bot] at this
  omega

/- **補題8.9 の証明の核（不足のある独立な代表）。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fill_slots {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : Submodule K V) {A : Type*} [Fintype A] [DecidableEq A] (D : A → Set V)
    (hD : ∀ α, (D α).Nonempty) (e : ℕ)
    (hcond : ∀ I : Finset A, I.card ≤ finrank K ↥((I.sup fun α => span K (D α)).map S.mkQ) + e) :
    ∃ d : A → V, (∀ α, d α ∈ D α) ∧
      Fintype.card A ≤ finrank K ↥((span K (Set.range d)).map S.mkQ) + e := by
  classical
  -- 補助空間との直積
  let E := Fin e → K
  let V' := (V ⧸ S) × E
  let iL : (V ⧸ S) →ₗ[K] V' := LinearMap.inl K _ _
  let iR : E →ₗ[K] V' := LinearMap.inr K _ _
  let T : Submodule K V' := LinearMap.range iR
  have hT : finrank K T = e := by
    rw [LinearMap.finrank_range_of_inj (LinearMap.inr_injective)]; simp [E]
  let Ub : A → Submodule K (V ⧸ S) := fun α => (span K (D α)).map S.mkQ
  let U' : A → Submodule K V' := fun α => (Ub α).map iL ⊔ T
  have hdisj : ∀ X : Submodule K (V ⧸ S), Disjoint (X.map iL) T := by
    intro X
    rw [Submodule.disjoint_def]
    rintro v ⟨x, -, rfl⟩ ⟨y, hy⟩
    have hx : x = 0 := by
      have := congrArg Prod.fst hy
      exact this.symm
    simp [hx]
  have hmapfr : ∀ X : Submodule K (V ⧸ S), finrank K ↥(X.map iL) = finrank K X := fun X =>
    (Submodule.equivMapOfInjective iL LinearMap.inl_injective X).finrank_eq.symm
  -- Rado の条件
  obtain ⟨u, hu, hli⟩ := rado_linear U' (fun I => by
    rcases I.eq_empty_or_nonempty with rfl | hI
    · simp
    · have hsup : I.sup U' = (I.sup Ub).map iL ⊔ T := by
        induction hI using Finset.Nonempty.cons_induction with
        | singleton a => simp [U']
        | cons a s ha hs ih =>
          rw [Finset.sup_cons, Finset.sup_cons, ih, Submodule.map_sup]
          simp only [U']
          rw [sup_sup_sup_comm, sup_idem]
      rw [hsup, finrank_sup_of_disjoint _ _ (hdisj _), hmapfr, hT]
      have h1 := hcond I
      have h2 : I.sup Ub = (I.sup fun α => span K (D α)).map S.mkQ := by
        rw [map_finset_sup]
      rw [h2]; exact h1)
  -- 候補集合から選ぶ
  let D' : A → Set V' := fun α => (iL ∘ S.mkQ) '' D α ∪ iR '' Set.range (Pi.basisFun K (Fin e))
  have hspan : ∀ α, U' α ≤ span K (D' α) := by
    intro α
    apply sup_le
    · show ((span K (D α)).map S.mkQ).map iL ≤ _
      rw [Submodule.map_span, Submodule.map_span, span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact subset_span (Or.inl ⟨x, hx, rfl⟩)
    · rintro _ ⟨v, rfl⟩
      have hv : v ∈ span K (Set.range (Pi.basisFun K (Fin e))) := by
        rw [(Pi.basisFun K (Fin e)).span_eq]; exact mem_top
      have : span K (Set.range (Pi.basisFun K (Fin e))) ≤
          (span K (D' α)).comap iR := by
        rw [span_le]; rintro _ ⟨i, rfl⟩
        exact subset_span (Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩)
      exact this hv
  obtain ⟨d', hd', hli'⟩ := li_pick D' u (fun α => hspan α (hu α)) hli
  -- 分類：左の候補から選ばれた点
  have hcases : ∀ α, (∃ x ∈ D α, d' α = iL (S.mkQ x)) ∨ d' α ∈ T := by
    intro α
    rcases hd' α with ⟨x, hx, h⟩ | ⟨v, -, h⟩
    · exact Or.inl ⟨x, hx, h.symm⟩
    · exact Or.inr ⟨v, h⟩
  choose dl hdl using fun α => (hD α)
  let d : A → V := fun α => if h : ∃ x ∈ D α, d' α = iL (S.mkQ x) then h.choose else dl α
  refine ⟨d, fun α => ?_, ?_⟩
  · simp only [d]; split_ifs with h
    · exact h.choose_spec.1
    · exact hdl α
  -- 次元の評価
  let P1 := {α // ∃ x ∈ D α, d' α = iL (S.mkQ x)}
  let P2 := {α // ¬ ∃ x ∈ D α, d' α = iL (S.mkQ x)}
  have hc : Fintype.card A = Fintype.card P1 + Fintype.card P2 := by
    rw [Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _)]
  -- `P2` は `T` の中の独立な族
  have hP2 : Fintype.card P2 ≤ e := by
    have hmem : ∀ a : P2, d' a ∈ T := fun a => (hcases a).resolve_left a.2
    let f : P2 → T := fun a => ⟨d' a, hmem a⟩
    have hf : LinearIndependent K f :=
      LinearIndependent.of_comp T.subtype (hli'.comp _ Subtype.val_injective)
    have := hf.fintype_card_le_finrank
    rwa [hT] at this
  -- `P1` の像は商で独立
  have hP1 : Fintype.card P1 ≤ finrank K ↥((span K (Set.range d)).map S.mkQ) := by
    have heq : ∀ a : P1, d' a = iL (S.mkQ (d a)) := by
      intro a
      simp only [d, dif_pos a.2]
      exact a.2.choose_spec.2
    have hli1 : LinearIndependent K (fun a : P1 => S.mkQ (d a)) := by
      have h1 : LinearIndependent K (fun a : P1 => d' a) := hli'.comp _ Subtype.val_injective
      have h2 : (fun a : P1 => d' a) = iL ∘ (fun a : P1 => S.mkQ (d a)) := funext heq
      rw [h2] at h1
      exact LinearIndependent.of_comp iL h1
    have hle : span K (Set.range fun a : P1 => S.mkQ (d a)) ≤ (span K (Set.range d)).map S.mkQ := by
      rw [span_le]; rintro _ ⟨a, rfl⟩
      exact ⟨d a, subset_span ⟨a, rfl⟩, rfl⟩
    calc Fintype.card P1 = finrank K ↥(span K (Set.range fun a : P1 => S.mkQ (d a))) :=
          (finrank_span_eq_card hli1).symm
      _ ≤ _ := Submodule.finrank_mono hle
  omega

end RectangularH3.DuetU2
end

/- DuetU2.GroupEmbed2 -/
section
/-!
# 組の係数を番号全体に延ばした版と、通常列による補充で全体に達する条件

* `J` の列 `jvec(u, w)` は `w` の、`u` と同じ `lc` をもつ点での値にしかよらない（`jvec_congr`）。
  第8.45節の核 `(T_A w, T_B w, 0)` のように、係数が同じ番号の別の組にも値をもってよい（`group_embed'`）。
* 先に取った列の張る空間 `S0` に、通常列を一本ずつ選ぶ枠 `D α` から補題6.24 で代表を選ぶと、
  `dim S0 + #枠 - e ≥ 全次元` なら全体を張る（`fill_top`）。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem jvec_congr (lc uo vsc : ι → ℂ) (y : ι → Fin b → ℂ) (u : ι) (w w' : ι → ℂ)
    (h : ∀ t, lc t = lc u → w t = w' t) : jvec lc uo vsc y u w = jvec lc uo vsc y u w' := by
  unfold jvec
  refine sum_congr rfl (fun t _ => ?_)
  split_ifs with ht
  · rw [h t ht.2]
  · rfl

/- **係数が番号の他の組にも値をもつ版。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem group_embed' {k l p Pn : ℕ} (hp : p ≤ Pn) (lc uo vsc : ι → ℂ) (dst : ι → Fin a)
    (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ) (Wsp : ι → Submodule ℂ (ι → ℂ))
    {κ3 : Type*} (t3i : κ3 → ι) (g3 : κ3 → Fin a) (g : Fin a)
    (Pm : Matrix (Fin k) (Fin b) ℂ) (Qm : Matrix (Fin l) (Fin c) ℂ)
    (e : Fin Pn → ι) (he : Function.Injective e)
    (s vv cc : Fin Pn → ℂ) (Y : Fin Pn → Fin k → ℂ) (ζ : Fin Pn → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
    (hlc : ∀ h h', lc (e h) = lc (e h')) (hs : ∀ h, uo (e h) = s h) (hv : ∀ h, vsc (e h) = vv h)
    (hY : ∀ h, Pm.mulVec (y (e h)) = Y h) (hz : ∀ h, Qm.mulVec (z (e h)) = ζ h)
    (hd : ∀ h, dst (e h) = g) (ht3 : ∀ h, ∃ k', g3 k' = g ∧ t3i k' = e h)
    (hW : ∀ w0 ∈ W, ∀ h, ∃ w ∈ Wsp (e h), ∀ t, lc t = lc (e h) → w t = wext hp e w0 t) :
    span ℂ (family69 hp s vv cc Y ζ W) ≤
      span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
        {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))}) := by
  -- `Wsp` を `wext` を含むように広げても `J` の列の集合は変わらない
  let Wsp' : ι → Submodule ℂ (ι → ℂ) := fun u =>
    Wsp u ⊔ span ℂ {w' | ∃ w ∈ Wsp u, ∀ t, lc t = lc u → w t = w' t}
  have hbig := group_embed hp lc uo vsc dst y z Wsp' t3i g3 g Pm Qm e he s vv cc Y ζ W hlc hs hv hY hz hd ht3
    (fun w0 hw0 h => by
      obtain ⟨w, hw, hwt⟩ := hW w0 hw0 h
      exact mem_sup_right (subset_span ⟨w, hw, hwt⟩))
  refine hbig.trans (span_le.mpr ?_)
  rintro x (hx | ⟨u, hu, w', hw', rfl⟩)
  · exact subset_span (Or.inl hx)
  · -- `w'` を `Wsp u` の元と `lc u` 上で一致させる
    have hJ : ∀ w' ∈ Wsp' u, tens (Pm.mulVec (jvec lc uo vsc y u w')) (Qm.mulVec (z u)) ∈
        span ℂ ({x | ∃ k', g3 k' = g ∧ x = tens (Pm.mulVec (y (t3i k'))) (Qm.mulVec (z (t3i k')))} ∪
          {x | ∃ u, dst u = g ∧ ∃ w ∈ Wsp u, x = tens (Pm.mulVec (jvec lc uo vsc y u w)) (Qm.mulVec (z u))}) := by
      intro w' hw'
      let L : (ι → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) :=
        (tensL1 (Qm.mulVec (z u))).comp (Pm.mulVecLin.comp (jvecL lc uo vsc y u))
      have hL : ∀ v, L v = tens (Pm.mulVec (jvec lc uo vsc y u v)) (Qm.mulVec (z u)) := fun v => rfl
      suffices hle : Wsp' u ≤ (span ℂ _).comap L by rw [← hL]; exact hle hw'
      refine sup_le ?_ (span_le.mpr ?_)
      · intro w hw; rw [mem_comap, hL]; exact subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)
      · rintro v ⟨w, hw, hwv⟩
        rw [SetLike.mem_coe, mem_comap, hL, ← jvec_congr lc uo vsc y u w v hwv]
        exact subset_span (Or.inr ⟨u, hu, w, hw, rfl⟩)
    exact hJ w' hw'

/- **補充で全体に達する。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fill_top {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (S0 : Submodule ℂ E) {A : Type*} [Fintype A] [DecidableEq A] (D : A → Set E)
    (hD : ∀ α, (D α).Nonempty) (e : ℕ)
    (hcond : ∀ I : Finset A, I.card ≤ finrank ℂ ↥((I.sup fun α => span ℂ (D α)).map S0.mkQ) + e)
    (htot : finrank ℂ E + e ≤ finrank ℂ S0 + Fintype.card A) :
    ∃ dd : A → E, (∀ α, dd α ∈ D α) ∧ S0 ⊔ span ℂ (Set.range dd) = ⊤ := by
  obtain ⟨dd, hdd, hcard⟩ := fill_slots S0 D hD e hcond
  refine ⟨dd, hdd, ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h1 := finrank_map_mkQ_add S0 (span ℂ (Set.range dd))
  rw [sup_comm] at h1
  have h2 := Submodule.finrank_le (S0 ⊔ span ℂ (Set.range dd))
  omega

end RectangularH3.DuetU2
end

/- U2Poly97 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Mix97 (prv:Fin a→Fin a) (d f:Fin a→ℕ) :=
  (i:Fin a)→Matrix (Lab prv d f i) (Lab prv d f i) ℂ

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def coeff97 (nxt:Fin a→Fin a) (C:Mix97 prv d f) (u:IBPt prv d f) (r:Fin (d u.1))
    (t:IBPt prv d f):ℂ:=
  if h:t.1=u.1 then (C (nxt u.1)).det * (C u.1).adjugate (Sum.inl r) (h ▸ t.2) else 0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def W97 (nxt:Fin a→Fin a) (C:Mix97 prv d f) (u:IBPt prv d f):=span ℂ (Set.range (coeff97 nxt C u))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exact97 (nxt:Fin a→Fin a) (X:∀i,Fin (d i)→Fin b→ℂ) (F:∀i,Fin (f i)→Fin b→ℂ)
    (C:Mix97 prv d f) (z:IBPt prv d f→Fin c→ℂ):
    WspAt (nw:=fun u=>d u.1) (wZ (b:=b) (c:=c) nxt) (ptZ X F C z)=W97 nxt C:=by
  funext u
  rw [WspAt_wZ]
  unfold WspAt W97
  apply congrArg (span ℂ)
  apply congrArg Set.range
  funext i t
  obtain ⟨j,k⟩:=t
  by_cases h:j=u.1
  · subst j
    rw [eval_wv,CmE_ptZ,CmE_ptZ]
    simp [coeff97]
  simp [wv,coeff97,h]

/- At the individual receiver only the polynomial columns need full span.
No separate regularity assumption is made on its intermediate bases. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem send97 (hc:0<c) (hpn:∀i,prv (nxt i)=i)
    (ne:∀i,prv i≠i) (ji:∀i,nxt i≠i) (jp:∀i,nxt i≠prv i)
    (sz:∀i,d i+d (prv i)+f i+d (nxt i)+f (nxt i)=b)
    (lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a)
    (hdist:∀j u:IBPt prv d f,j≠u→j.1=u.1→lc j≠lc u ∨ uo j≠uo u)
    (hdst:∀j u:IBPt prv d f,j.1=u.1→lc j=lc u→dst j=dst u)
    (hcv:∀g,∃ (X:∀i,Fin (d i)→Fin b→ℂ) (F:∀i,Fin (f i)→Fin b→ℂ)
      (C:Mix97 prv d f) (z:IBPt prv d f→Fin c→ℂ),
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst (yC X F C) z (W97 nxt C)
        (Prod.fst:IBPt prv d f × Fin a→_) Prod.snd g)=⊤):
    ComplexSpanD a b c (Fintype.card (IBPt prv d f)):=by
  refine intbasisZ_generic (le_refl 2) hc hpn lc uo vsc dst hdist hdst
    (Prod.fst:IBPt prv d f × Fin a→_) Prod.snd (fun u=>?_) (fun g=>?_)
  · obtain ⟨y,X,hB,all⟩:=source58 ne ji jp sz
    obtain ⟨F,C,det,_,sp,_⟩:=concrete_of_vectors y X hB
    refine ⟨ptZ X F C (fun _ _=>0),?_⟩
    simp_rw [evV_yZ]
    refine hF_of_basis _ nxt u.1 (by rw [CmE_ptZ];exact det _) (by rw [CmE_ptZ];exact det _) ?_
    rw [basisE_ptZ,basisE_ptZ,sp,sp]
    exact all _
  obtain ⟨X,F,C,z,top⟩:=hcv g
  refine ⟨ptZ X F C z,?_⟩
  rw [exact97,show (fun t=>evV (ptZ X F C z) (yZ (c:=c) t))=yC X F C from
      funext (evV_yZ_ptZ X F C z),
      show (fun t=>evV (ptZ X F C z) (zZ (b:=b) t))=z from funext (evV_zZ_ptZ X F C z)]
  exact top

end
end RectangularH3.U2Jan
end

/- U2Drop62 -/
section
open RectangularH3.DuetU2 Submodule Module Finset
namespace RectangularH3.U2Jan
noncomputable section
variable {ι:Type} {c k l:ℕ}

/- Fix the projected third vectors arbitrarily outside the two dropped blocks.
    Assign a coordinate vector to each dropped point. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem drop62 (A:Set ι) [Fintype A] (h:c=Fintype.card A+l)
    (ζ:ι→Fin l→ℂ) (zero:∀i,i∈A→ζ i=0):
    ∃ (z:ι→Fin c→ℂ) (Q:Matrix (Fin l) (Fin c) ℂ), Function.Surjective Q.mulVec ∧
      (∀ v,Q.mulVec v=0 → v∈span ℂ (z '' A)) ∧ ∀i,Q.mulVec (z i)=ζ i :=by
  classical
  let e:A ⊕ Fin l ≃ Fin c:=Fintype.equivOfCardEq (by simp [h])
  let L:(Fin c→ℂ)→ₗ[ℂ](Fin l→ℂ):=
    {toFun:=fun v j=>v (e (.inr j))
     map_add':=by intros;rfl
     map_smul':=by intros;rfl}
  let S:(Fin l→ℂ)→Fin c→ℂ:=fun x j=>Sum.elim (fun _=>0) x (e.symm j)
  have ls (x:Fin l→ℂ):L (S x)=x:=by
    funext j
    change S x (e (.inr j))=x j
    simp [S]
  let z:ι→Fin c→ℂ:=fun i=>if hi:i∈A then Pi.single (e (.inl ⟨i,hi⟩)) 1 else S (ζ i)
  refine ⟨z,LinearMap.toMatrix' L,?_,?_,?_⟩
  · intro x
    exact ⟨S x,by rw [LinearMap.toMatrix'_mulVec,ls]⟩
  · intro v hv
    rw [LinearMap.toMatrix'_mulVec] at hv
    have decomp:v=∑ i:A,v (e (.inl i)) • z i.val:=by
      funext j
      obtain ⟨(i|t),rfl⟩:=e.surjective j
      · rw [Finset.sum_apply,Finset.sum_eq_single i]
        · simp [z,i.property]
        · intro u _ ne
          simp [z,u.property,Ne.symm ne]
        simp
      have vz:v (e (.inr t))=0:=congrFun hv t
      rw [vz,Finset.sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro u _
      simp [z,u.property]
    rw [decomp]
    exact sum_mem fun i _=>smul_mem _ _ (Submodule.subset_span ⟨i.val,i.property,rfl⟩)
  intro i
  rw [LinearMap.toMatrix'_mulVec]
  by_cases hi:i∈A
  · rw [zero i hi]
    funext t
    change z i (e (.inr t))=0
    simp [z,hi]
  simp only [z,dif_neg hi,ls]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem proj62 (U:Submodule ℂ (Fin c→ℂ)) (hk:finrank ℂ U+k=c):
    ∃ P:Matrix (Fin k) (Fin c) ℂ,Function.Surjective P.mulVec ∧
      ∀ v,P.mulVec v=0 ↔ v∈U:=by
  have hd:=Submodule.finrank_quotient_add_finrank U
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  have eq:k=finrank ℂ ((Fin c→ℂ) ⧸ U):=by omega
  subst k
  exact ⟨quotMat U,quotMat_surjective U,quotMat_mulVec_eq_zero U⟩
end
end RectangularH3.U2Jan
end

/- U2Lift98 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def draw98 (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ) (t:IBPt prv d f):=
  ∑ k:Lab prv d f t.1,C t.1 t.2 k • D (tag57 (prv:=prv) t.1 k)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem basis98 (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ):
    draw98 C D = yC (fun i j=>D (.inl ⟨i,j⟩)) (fun i j=>D (.inr ⟨i,j⟩)) C:=by
  funext t
  unfold draw98 yC
  apply Finset.sum_congr rfl
  rintro (k|k|k) _ <;> rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lift98 (g:Fin a) (ne:prv g≠g) (dim:b=d g+d (prv g)+f g+K)
    (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ) (unit:C g=1)
    (zero:∀k:Lab prv d f g,D (tag57 (prv:=prv) g k)=0):
    ∃ (X:∀i,Fin (d i)→Fin b→ℂ) (F:∀i,Fin (f i)→Fin b→ℂ) (P:Matrix (Fin K) (Fin b) ℂ),
      (∀v,P.mulVec v=0→v∈span ℂ ((yC X F C) '' {t:IBPt prv d f|t.1=g})) ∧
      (∀t,P.mulVec (yC X F C t)=draw98 C D t):=by
  classical
  let tag:Lab prv d f g→ID57 d f:=tag57 (prv:=prv) g
  have h:b=Fintype.card (Set.range tag)+K:=by
    have tg:Function.Injective tag:=tagInj57 g ne
    rw [←Fintype.card_congr (Equiv.ofInjective tag tg)]
    simpa only [Lab,Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using dim
  obtain ⟨z,P,_,ker,pr⟩:=drop62 (Set.range tag) h D (by rintro _ ⟨k,rfl⟩;exact zero k)
  refine ⟨fun i j=>z (.inl ⟨i,j⟩),fun i j=>z (.inr ⟨i,j⟩),P,?_,?_⟩
  · intro v hv
    apply (show span ℂ (z '' Set.range tag)≤_ from ?_) (ker v hv)
    rw [←basis98]
    apply span_mono
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    refine ⟨⟨g,k⟩,rfl,?_⟩
    simp [draw98,unit,Matrix.one_apply,tag]
  intro t
  rw [←basis98]
  change P.mulVecLin (draw98 C z t)=_
  unfold draw98
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  exact congrArg (fun y=>C t.1 t.2 k • y) (pr _)

section
variable {I:Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem jvec98 (lc uo vsc:I→ℂ) (P:Matrix (Fin K) (Fin b) ℂ)
    (y:I→Fin b→ℂ) (Y:I→Fin K→ℂ) (proj:∀i,P.mulVec (y i)=Y i)
    (u:I) (w:I→ℂ) :
    P.mulVec (jvec lc uo vsc y u w)=jvec lc uo vsc Y u w:=by
  change P.mulVecLin _=_
  unfold jvec
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change _ • P.mulVec (y i)=_
  rw [proj]
end

end
end RectangularH3.U2Jan
end

/- DuetU2.ABound -/
section
/-!
# 第8.58節 一組の階数の下界 `A(x, l; P, n)`

第二・第三空間の次元を `x, l` にしたとき、基本点 `P` 個だけの組の列族 (69)（`n = d + 1`）の一般の階数は
```
A(x,l;P,n) = 0                                   (min(x,l) ≤ 0)
           = min(x,n) min(l,P)                   (P ≤ l または x ≤ n)
           = min(Pn, l max(n, min(x, P-3)))      (その他)
```
以上である（`abound_realized`）。第二行は補題8.5 の第一主張、第三行は `n` 次元で第一主張を使うか、
`min(x, P-3)` 次元で第二主張（(70) は `K ≤ P - 3` から従う）を使って `C^x` に埋め込む。
-/

namespace RectangularH3.DuetU2

open Module Submodule

/- 下界 `A(x, l; P, n)`。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Abound (x l P n : ℕ) : ℕ :=
  if x = 0 ∨ l = 0 then 0
  else if P ≤ l ∨ x ≤ n then min x n * min l P
  else min (P * n) (l * max n (min x (P - 3)))

/- **一組の階数の下界 `A` が実現される。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem abound_realized {P x l d : ℕ} (hdP : d + 1 ≤ P) :
    ∃ (s vv cc : Fin P → ℂ) (Y : Fin P → Fin x → ℂ) (z : Fin P → Fin l → ℂ)
      (W : Submodule ℂ (Fin P → ℂ)),
      Function.Injective s ∧ finrank ℂ W = d ∧
      Abound x l P (d + 1) ≤ finrank ℂ (span ℂ (family69 (le_refl P) s vv cc Y z W)) := by
  obtain ⟨s1, v1, c1, Y1, z1, W1, hs1, -, hW1, -, hr1⟩ :=
    lemma85_first_lower (F := ℂ) (Kd := x) (l := l) (le_refl P) hdP
  by_cases h0 : x = 0 ∨ l = 0
  · exact ⟨s1, v1, c1, Y1, z1, W1, hs1, hW1, by simp [Abound, h0]⟩
  by_cases h1 : P ≤ l ∨ x ≤ d + 1
  · refine ⟨s1, v1, c1, Y1, z1, W1, hs1, hW1, ?_⟩
    simp only [Abound, h0, h1, if_false, if_true]
    calc min x (d + 1) * min l P = min P l * min x (d + 1) := by rw [mul_comm, min_comm l P]
      _ ≤ _ := hr1
  push Not at h0 h1
  obtain ⟨hx0, hl0⟩ := h0
  obtain ⟨hlP, hxn⟩ := h1
  by_cases h2 : min x (P - 3) ≤ d + 1
  · -- `n` 次元で第一主張
    refine ⟨s1, v1, c1, Y1, z1, W1, hs1, hW1, ?_⟩
    have hmax : max (d + 1) (min x (P - 3)) = d + 1 := max_eq_left h2
    simp only [Abound, hx0, hl0, or_self, if_false, not_le.mpr hlP, not_le.mpr hxn, hmax]
    have e1 : min P l = l := min_eq_right hlP.le
    have e2 : min x (d + 1) = d + 1 := min_eq_right hxn.le
    rw [e1, e2] at hr1
    exact (min_le_right _ _).trans hr1
  · -- `K = min(x, P-3)` 次元で第二主張を使い、`C^x` に埋め込む
    push Not at h2
    set K := min x (P - 3) with hK
    have hKx : K ≤ x := min_le_left _ _
    have hKP : K ≤ P - 3 := min_le_right _ _
    have h70 : min K ((P * (d + 1) + l - 1) / l) + 3 ≤ P := by
      have := min_le_left K ((P * (d + 1) + l - 1) / l)
      omega
    obtain ⟨s, vv, cc, Y, z, W, hs, hW, hr⟩ :=
      lemma85_second (le_refl P) (Nat.pos_of_ne_zero hl0) hlP h2 h70
    refine ⟨s, vv, cc, fun h (r : Fin x) => if hr : (r : ℕ) < K then Y h ⟨r, hr⟩ else 0, z, W, hs, hW, ?_⟩
    have hpad := family69_pad (le_refl P) hKx s vv cc Y z W
    have hmax : max (d + 1) (min x (P - 3)) = K := max_eq_right h2.le
    simp only [Abound, hx0, hl0, or_self, if_false, not_le.mpr hlP, not_le.mpr hxn]
    rw [hmax]
    calc min (P * (d + 1)) (l * K) = min (P * (d + 1)) (K * l) := by rw [mul_comm l K]
      _ ≤ _ := hr
      _ ≤ _ := hpad

end RectangularH3.DuetU2
end

/- DuetU2.JBound -/
section
/-!
# 第8.58節 二組の階数の下界（第二空間の直和分割）

二組の列族 (69) を同じ `C^x ⊗ C^l` に置く。第二空間を `C^x = C^v ⊕ C^w` に分け、第一組を前の `v` 座標、
第二組を後の `w` 座標に置けば、二組の張る空間は交わらず、階数は和になる（`jsplit_realized`）：

  `A(v, l; P, n) + A(w, l; Q, n') ≤ rank`。

これは論文の `J(x,l)` の第三の場合の式 `A(v,l;P,n) + A(x−v,l;Q,n')` に当たる。
-/

namespace RectangularH3.DuetU2

open Module Submodule

/- 行列の行を線形写像で写す。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def rowMap {k k' l : ℕ} (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) :
    (Fin k' → Fin l → ℂ) →ₗ[ℂ] (Fin k → Fin l → ℂ) where
  toFun T r m := M (fun r' => T r' m) r
  map_add' T T' := by funext r m; simp only [Pi.add_apply]; rw [show (fun r' => T r' m + T' r' m) =
    (fun r' => T r' m) + (fun r' => T' r' m) from rfl, map_add]; rfl
  map_smul' c T := by funext r m; simp only [Pi.smul_apply, RingHom.id_apply]; rw [show (fun r' => c • T r' m) =
    c • (fun r' => T r' m) from rfl, map_smul]; rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rowMap_tensor {k k' l : ℕ} (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (y : Fin k' → ℂ) (z : Fin l → ℂ) :
    rowMap M (tensor y z) = tensor (M y) z := by
  funext r m
  simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, tensor]
  rw [show (fun r' => y r' * z m) = z m • y by funext r'; simp [mul_comm], map_smul]
  simp [mul_comm]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rowMap_injective {k k' l : ℕ} (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (hM : Function.Injective M) :
    Function.Injective (rowMap (l := l) M) := by
  intro T T' h
  funext r' m
  have : M (fun r' => T r' m) = M (fun r' => T' r' m) := by
    funext r; exact congrFun (congrFun h r) m
  exact congrFun (hM this) r'

/- 列族 (69) の第二ベクトルを線形写像で写すと、族は `rowMap` の像になる。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem family69_rowMap {p P k k' l : ℕ} (hp : p ≤ P) (s v c : Fin P → ℂ) (Y : Fin P → Fin k' → ℂ)
    (z : Fin P → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ)) (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) :
    rowMap M '' family69 hp s v c Y z W ⊆ family69 hp s v c (fun h => M (Y h)) z W := by
  rintro _ ⟨T, hT, rfl⟩
  rcases hT with ⟨h, rfl⟩ | ⟨h, w, hw, rfl⟩
  · exact Or.inl ⟨h, by rw [rowMap_tensor]⟩
  · refine Or.inr ⟨h, w, hw, ?_⟩
    rw [rowMap_tensor, map_sum]
    simp only [map_smul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finrank_family69_rowMap {p P k k' l : ℕ} (hp : p ≤ P) (s v c : Fin P → ℂ)
    (Y : Fin P → Fin k' → ℂ) (z : Fin P → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ))
    (M : (Fin k' → ℂ) →ₗ[ℂ] (Fin k → ℂ)) (hM : Function.Injective M) :
    finrank ℂ (span ℂ (family69 hp s v c Y z W)) =
      finrank ℂ (span ℂ (rowMap M '' family69 hp s v c Y z W)) := by
  rw [Submodule.span_image]
  exact (Submodule.equivMapOfInjective _ (rowMap_injective M hM) _).finrank_eq

/- 前の座標への埋め込み。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def embL (v w : ℕ) : (Fin v → ℂ) →ₗ[ℂ] (Fin (v + w) → ℂ) where
  toFun y := Fin.append y 0
  map_add' y y' := by
    funext r; refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c y := by
    funext r; refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Fin.append_left, Fin.append_right]

/- 後の座標への埋め込み。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def embR (v w : ℕ) : (Fin w → ℂ) →ₗ[ℂ] (Fin (v + w) → ℂ) where
  toFun y := Fin.append 0 y
  map_add' y y' := by
    funext r; refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c y := by
    funext r; refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Fin.append_left, Fin.append_right]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem embL_injective (v w : ℕ) : Function.Injective (embL v w) := by
  intro y y' h; funext i
  have := congrFun h (Fin.castAdd w i)
  simpa [embL, Fin.append_left] using this

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem embR_injective (v w : ℕ) : Function.Injective (embR v w) := by
  intro y y' h; funext i
  have := congrFun h (Fin.natAdd v i)
  simpa [embR, Fin.append_right] using this

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem range_rowMap_disjoint (v w l : ℕ) :
    Disjoint (LinearMap.range (rowMap (l := l) (embL v w))) (LinearMap.range (rowMap (l := l) (embR v w))) := by
  rw [Submodule.disjoint_def]
  rintro T ⟨A, rfl⟩ ⟨B, hB⟩
  funext r m
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · have := congrFun (congrFun hB (Fin.castAdd w i)) m
    simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, embL, embR, Fin.append_left,
      Pi.zero_apply] at this
    simp [rowMap, embL, Fin.append_left, ← this]
  · simp [rowMap, embL, Fin.append_right]

/- **二組の下界（第二空間の直和分割）。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem jsplit_realized {P Q v w l d d' : ℕ} (hdP : d + 1 ≤ P) (hdQ : d' + 1 ≤ Q) :
    ∃ (s1 v1 c1 : Fin P → ℂ) (Y1 : Fin P → Fin (v + w) → ℂ) (z1 : Fin P → Fin l → ℂ)
      (W1 : Submodule ℂ (Fin P → ℂ))
      (s2 v2 c2 : Fin Q → ℂ) (Y2 : Fin Q → Fin (v + w) → ℂ) (z2 : Fin Q → Fin l → ℂ)
      (W2 : Submodule ℂ (Fin Q → ℂ)),
      Function.Injective s1 ∧ finrank ℂ W1 = d ∧ Function.Injective s2 ∧ finrank ℂ W2 = d' ∧
      Abound v l P (d + 1) + Abound w l Q (d' + 1) ≤
        finrank ℂ (span ℂ (family69 (le_refl P) s1 v1 c1 Y1 z1 W1 ∪
          family69 (le_refl Q) s2 v2 c2 Y2 z2 W2)) := by
  obtain ⟨s1, v1, c1, Y1, z1, W1, hs1, hW1, hr1⟩ := abound_realized (x := v) (l := l) hdP
  obtain ⟨s2, v2, c2, Y2, z2, W2, hs2, hW2, hr2⟩ := abound_realized (x := w) (l := l) hdQ
  refine ⟨s1, v1, c1, fun h => embL v w (Y1 h), z1, W1, s2, v2, c2, fun h => embR v w (Y2 h), z2, W2,
    hs1, hW1, hs2, hW2, ?_⟩
  set F1 := family69 (le_refl P) s1 v1 c1 Y1 z1 W1
  set F2 := family69 (le_refl Q) s2 v2 c2 Y2 z2 W2
  have e1 := finrank_family69_rowMap (le_refl P) s1 v1 c1 Y1 z1 W1 (embL v w) (embL_injective v w)
  have e2 := finrank_family69_rowMap (le_refl Q) s2 v2 c2 Y2 z2 W2 (embR v w) (embR_injective v w)
  have hsub1 := family69_rowMap (le_refl P) s1 v1 c1 Y1 z1 W1 (embL v w)
  have hsub2 := family69_rowMap (le_refl Q) s2 v2 c2 Y2 z2 W2 (embR v w)
  set G1 := span ℂ (rowMap (l := l) (embL v w) '' F1)
  set G2 := span ℂ (rowMap (l := l) (embR v w) '' F2)
  have hdisj : Disjoint G1 G2 := by
    refine (range_rowMap_disjoint v w l).mono ?_ ?_
    · rw [span_le]; rintro _ ⟨T, -, rfl⟩; exact ⟨T, rfl⟩
    · rw [span_le]; rintro _ ⟨T, -, rfl⟩; exact ⟨T, rfl⟩
  have hle : G1 ⊔ G2 ≤ span ℂ (family69 (le_refl P) s1 v1 c1 (fun h => embL v w (Y1 h)) z1 W1 ∪
      family69 (le_refl Q) s2 v2 c2 (fun h => embR v w (Y2 h)) z2 W2) := by
    rw [span_union]
    exact sup_le_sup (span_mono hsub1) (span_mono hsub2)
  calc Abound v l P (d + 1) + Abound w l Q (d' + 1)
      ≤ finrank ℂ G1 + finrank ℂ G2 := Nat.add_le_add (e1 ▸ hr1) (e2 ▸ hr2)
    _ = finrank ℂ ↥(G1 ⊔ G2) := by
        have := Submodule.finrank_sup_add_finrank_inf_eq G1 G2
        rw [hdisj.eq_bot, finrank_bot] at this; omega
    _ ≤ _ := Submodule.finrank_mono hle

end RectangularH3.DuetU2
end

/- DuetU2.Fam85 -/
section
/-!
# (69) の列族を行列で表し、射影（座標の切り詰め）と両立させる

第8.58〜8.59節の下界 `J(x, l)`、`H(x)` では、補充方向や追加点の第三直線で割った後の階数を使う。
補充方向を第二空間の末尾の座標、追加点の直線を第三空間の末尾の座標に取れば、割ることは
`Y`、`z` の座標の切り詰めになる。ここでは

* 対角の自由な値 `cc` は張る空間を変えないこと（`span_family69_cc`）、
* `W` の基底 `Wb` の行だけを使った列 `famCols` が (69) と同じ空間を張ること（`span_famCols`）、
* 列を並べた行列 `famMat` の階数がその次元であり（`rank_famMat`）、
  `Y`、`z` を切り詰めた列族の行列は行の部分行列であること（`famMat_trunc`）

を示す。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

variable {p P K l d : ℕ}

/- 基底の行と対角零で作った (69) の列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def famCols (hp : p ≤ P) (s vv : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) : (Fin P ⊕ Fin P × Fin d) → Fin K → Fin l → ℂ :=
  Sum.elim (fun h => tensor (Y h) (z h))
    (fun hr => tensor (∑ j : Fin p, (Wb hr.2 j * ratio s vv 0 hr.1 (Fin.castLE hp j)) • Y (Fin.castLE hp j))
      (z hr.1))

/- `J` の列は係数について線形で、対角の値は通常列の倍を足すだけ。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem famJ_cc (hp : p ≤ P) (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (w : Fin p → ℂ) (h : Fin P) :
    tensor (∑ j : Fin p, (w j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h) =
      tensor (∑ j : Fin p, (w j * ratio s vv 0 h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h) +
        (∑ j : Fin p, if Fin.castLE hp j = h then w j * cc h else 0) • tensor (Y h) (z h) := by
  have hsplit : ∑ j : Fin p, (w j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j) =
      ∑ j : Fin p, (w j * ratio s vv 0 h (Fin.castLE hp j)) • Y (Fin.castLE hp j) +
        (∑ j : Fin p, if Fin.castLE hp j = h then w j * cc h else 0) • Y h := by
    rw [sum_smul, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    by_cases hj : Fin.castLE hp j = h
    · simp only [ratio, if_pos hj, Pi.zero_apply, mul_zero, zero_smul, zero_add]; rw [hj]
    · simp [ratio, hj]
  rw [hsplit]
  funext a b
  simp [tensor, add_mul, mul_assoc]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem famJ_lin (hp : p ≤ P) (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (h : Fin P) : ∃ L : (Fin p → ℂ) →ₗ[ℂ] (Fin K → Fin l → ℂ), ∀ w,
      L w = tensor (∑ j : Fin p, (w j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h) := by
  refine ⟨{ toFun := fun w => tensor (∑ j : Fin p, (w j * ratio s vv cc h (Fin.castLE hp j)) •
      Y (Fin.castLE hp j)) (z h), map_add' := ?_, map_smul' := ?_ }, fun w => rfl⟩
  · intro w w'; funext a b
    simp only [tensor, Pi.add_apply, add_mul, add_smul, sum_add_distrib, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  · intro c w; funext a b
    simp only [tensor, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl (fun j _ => by ring)

/- **対角の値と係数の基底は張る空間を変えない。** -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem span_famCols (hp : p ≤ P) (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) :
    span ℂ (Set.range (famCols hp s vv Y z Wb)) = span ℂ (family69 hp s vv cc Y z (span ℂ (Set.range Wb))) := by
  classical
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨col, rfl⟩
    rcases col with h | ⟨h, r⟩
    · exact subset_span (Or.inl ⟨h, rfl⟩)
    · show famCols hp s vv Y z Wb (Sum.inr (h, r)) ∈ _
      simp only [famCols, Sum.elim_inr]
      have e := famJ_cc hp s vv cc Y z (Wb r) h
      have hmem : tensor (∑ j : Fin p, (Wb r j * ratio s vv cc h (Fin.castLE hp j)) • Y (Fin.castLE hp j)) (z h)
          ∈ span ℂ (family69 hp s vv cc Y z (span ℂ (Set.range Wb))) :=
        subset_span (Or.inr ⟨h, Wb r, subset_span ⟨r, rfl⟩, rfl⟩)
      have ho : tensor (Y h) (z h) ∈ span ℂ (family69 hp s vv cc Y z (span ℂ (Set.range Wb))) :=
        subset_span (Or.inl ⟨h, rfl⟩)
      rw [e] at hmem
      have := sub_mem hmem (smul_mem _ (∑ j : Fin p, if Fin.castLE hp j = h then Wb r j * cc h else 0) ho)
      simpa using this
  · rw [span_le]
    rintro _ (⟨h, rfl⟩ | ⟨h, w, hw, rfl⟩)
    · exact subset_span ⟨Sum.inl h, rfl⟩
    · rw [famJ_cc hp s vv cc Y z w h]
      refine add_mem ?_ (smul_mem _ _ (subset_span ⟨Sum.inl h, rfl⟩))
      obtain ⟨L, hL⟩ := famJ_lin hp s vv 0 Y z h
      rw [← hL]
      have hle : span ℂ (Set.range Wb) ≤ (span ℂ (Set.range (famCols hp s vv Y z Wb))).comap L := by
        rw [span_le]; rintro _ ⟨r, rfl⟩
        rw [SetLike.mem_coe, mem_comap, hL]
        exact subset_span ⟨Sum.inr (h, r), rfl⟩
      exact hle hw

/- 列を並べた行列（行は第二・第三座標の組）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def famMat (hp : p ≤ P) (s vv : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) : Matrix (Fin K × Fin l) (Fin P ⊕ Fin P × Fin d) ℂ :=
  Matrix.of fun ab col => famCols hp s vv Y z Wb col ab.1 ab.2

/- 行列の階数は列の張る空間の次元。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rank_of_cols {K' l' : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin K' → Fin l' → ℂ) :
    (Matrix.of fun (ab : Fin K' × Fin l') i => v i ab.1 ab.2).rank = finrank ℂ (span ℂ (Set.range v)) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hr : Set.range v = (curryE K' l').toLinearMap ''
      Set.range (Matrix.of fun (ab : Fin K' × Fin l') i => v i ab.1 ab.2).col := by
    rw [← Set.range_comp]; rfl
  rw [hr, ← Submodule.map_span, LinearEquiv.finrank_map_eq]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rank_famMat (hp : p ≤ P) (s vv cc : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) :
    (famMat hp s vv Y z Wb).rank = finrank ℂ (span ℂ (family69 hp s vv cc Y z (span ℂ (Set.range Wb)))) := by
  rw [← span_famCols hp s vv cc Y z Wb]
  exact rank_of_cols _

/- **切り詰め。** `Y`、`z` の座標を初めの `x`、`m` 個に切り詰めた列族の行列は行の部分行列。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem famMat_trunc (hp : p ≤ P) (s vv : Fin P → ℂ) (Y : Fin P → Fin K → ℂ) (z : Fin P → Fin l → ℂ)
    (Wb : Fin d → Fin p → ℂ) {x m : ℕ} (hx : x ≤ K) (hm : m ≤ l) :
    famMat hp s vv (fun h a => Y h (Fin.castLE hx a)) (fun h b => z h (Fin.castLE hm b)) Wb =
      (famMat hp s vv Y z Wb).submatrix (fun ab => (Fin.castLE hx ab.1, Fin.castLE hm ab.2)) id := by
  ext ab col
  rcases col with h | ⟨h, r⟩
  · rfl
  · simp [famMat, famCols, tensor, Finset.sum_apply]

end RectangularH3.DuetU2
end

/- DuetU2.Fam85P -/
section
/-!
# 二つの組の (69) の列族：切り詰めた階数の条件を一般の点で同時に課す

傾き `s`、速度 `v`、第二ベクトル `Y`、第三ベクトル `z`、係数空間の基底 `Wb` を変数とし、
`J` の列の分母 `s_j - s_h` を払った多項式の列を作る（`famColsP`）。傾きが相異なる点では、各列は
もとの列の非零倍なので階数は変わらない（`rank_evalP`）。

二つの組について、有限個の「`Y`、`z` を初めの `x_i`、`m_i` 座標に切り詰めたときの階数 `≥ J_i`」が
それぞれ何らかのデータで実現されるなら、傾きが相異なり係数の基底が独立な一つのデータで全てが同時に成り立つ
（`fam_generic_two`）。第8.58節の `J(x, l)` と第8.59節の `J(x, l-1)`、`J(x, l-2)` をまとめて課すのに使う。
-/

namespace RectangularH3.DuetU2

open Finset Matrix Module Submodule

variable {σ : Type*}

/- 有限個の非零多項式は共通の一点で全て消えない。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem exists_eval_ne_zero_finset (fs : Finset (MvPolynomial σ ℂ)) (h : ∀ f ∈ fs, f ≠ 0) :
    ∃ x : σ → ℂ, ∀ f ∈ fs, MvPolynomial.eval x f ≠ 0 := by
  classical
  have hQ0 : ∏ f ∈ fs, f ≠ 0 := Finset.prod_ne_zero_iff.mpr h
  obtain ⟨x, hx⟩ : ∃ x : σ → ℂ, MvPolynomial.eval x (∏ f ∈ fs, f) ≠ 0 := by
    by_contra! hall
    exact hQ0 (MvPolynomial.funext (fun x => by rw [hall x, map_zero]))
  refine ⟨x, fun f hf => ?_⟩
  rw [map_prod] at hx
  exact (Finset.prod_ne_zero_iff.mp hx) f hf

/- 一般の階数の条件を一つの非零多項式で表す。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem minor_of_genericRankGE {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n (MvPolynomial σ ℂ)) {k : ℕ} (h : GenericRankGE M k) :
    ∃ f : MvPolynomial σ ℂ, f ≠ 0 ∧ ∀ x : σ → ℂ, MvPolynomial.eval x f ≠ 0 →
      k ≤ (M.map (MvPolynomial.eval x)).rank := by
  classical
  obtain ⟨r, c, hrc⟩ := h
  refine ⟨(M.submatrix r c).det, hrc, fun x hx => ?_⟩
  have : (M.map (MvPolynomial.eval x)).submatrix r c = (M.submatrix r c).map (MvPolynomial.eval x) := rfl
  have h2 := le_rank_of_det_submatrix_ne_zero (M.map (MvPolynomial.eval x)) r c
    (by rw [this, det_map_eval]; exact hx)
  simpa using h2

variable {p P K l d : ℕ}

/- 分母の積。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def denomS (s : Fin P → ℂ) (h : Fin P) : ℂ := ∏ j' ∈ univ.erase h, (s j' - s h)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem denomS_ne_zero (s : Fin P → ℂ) (hs : Function.Injective s) (h : Fin P) : denomS s h ≠ 0 := by
  unfold denomS
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1 (hs e))

/- 分母を払った比の多項式。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def coefP (sP vP : Fin P → MvPolynomial σ ℂ) (h j : Fin P) : MvPolynomial σ ℂ :=
  if j = h then 0 else (vP j - vP h) * ∏ j' ∈ (univ.erase h).erase j, (sP j' - sP h)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eval_coefP (sP vP : Fin P → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hs : Function.Injective fun h => MvPolynomial.eval x (sP h)) (h j : Fin P) :
    MvPolynomial.eval x (coefP sP vP h j) =
      denomS (fun h => MvPolynomial.eval x (sP h)) h *
        ratio (fun h => MvPolynomial.eval x (sP h)) (fun h => MvPolynomial.eval x (vP h)) 0 h j := by
  unfold coefP ratio denomS
  by_cases hj : j = h
  · simp [hj]
  · rw [if_neg hj, if_neg hj, ← Finset.mul_prod_erase (univ.erase h) _ (Finset.mem_erase.mpr ⟨hj, mem_univ j⟩)]
    have hne : MvPolynomial.eval x (sP j) - MvPolynomial.eval x (sP h) ≠ 0 :=
      sub_ne_zero.mpr (fun e => hj (hs e))
    simp only [map_mul, map_sub, map_prod]
    field_simp

/- 多項式の列（行は第二・第三座標の組）。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def famColsP (hp : p ≤ P) (sP vP : Fin P → MvPolynomial σ ℂ) (YP : Fin P → Fin K → MvPolynomial σ ℂ)
    (zP : Fin P → Fin l → MvPolynomial σ ℂ) (WP : Fin d → Fin p → MvPolynomial σ ℂ) :
    (Fin P ⊕ Fin P × Fin d) → Fin K × Fin l → MvPolynomial σ ℂ :=
  Sum.elim (fun h ab => YP h ab.1 * zP h ab.2)
    (fun hr ab => ∑ j : Fin p, WP hr.2 j * coefP sP vP hr.1 (Fin.castLE hp j) * YP (Fin.castLE hp j) ab.1 *
      zP hr.1 ab.2)

/- 列の倍率。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def colScale (s : Fin P → ℂ) : (Fin P ⊕ Fin P × Fin d) → ℂ :=
  Sum.elim (fun _ => 1) (fun hr => denomS s hr.1)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem colScale_ne_zero (s : Fin P → ℂ) (hs : Function.Injective s) (col : Fin P ⊕ Fin P × Fin d) :
    colScale s col ≠ 0 := by
  rcases col with h | ⟨h, r⟩
  · simp [colScale]
  · exact denomS_ne_zero s hs h

/- 評価した多項式の列の値。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
noncomputable def evD {n : ℕ} (x : σ → ℂ) (f : Fin P → Fin n → MvPolynomial σ ℂ) : Fin P → Fin n → ℂ :=
  fun h a => MvPolynomial.eval x (f h a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eval_famColsP (hp : p ≤ P) (sP vP : Fin P → MvPolynomial σ ℂ) (YP : Fin P → Fin K → MvPolynomial σ ℂ)
    (zP : Fin P → Fin l → MvPolynomial σ ℂ) (WP : Fin d → Fin p → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hs : Function.Injective fun h => MvPolynomial.eval x (sP h)) (col : Fin P ⊕ Fin P × Fin d)
    (ab : Fin K × Fin l) :
    MvPolynomial.eval x (famColsP hp sP vP YP zP WP col ab) =
      colScale (fun h => MvPolynomial.eval x (sP h)) col *
        famCols hp (fun h => MvPolynomial.eval x (sP h)) (fun h => MvPolynomial.eval x (vP h))
          (evD x YP) (evD x zP) (evD x WP) col ab.1 ab.2 := by
  rcases col with h | ⟨h, r⟩
  · simp [famColsP, famCols, colScale, tensor, evD]
  · simp only [famColsP, famCols, colScale, Sum.elim_inr, tensor, map_sum, map_mul, eval_coefP sP vP x hs,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, evD]
    refine sum_congr rfl (fun j _ => by ring)

end RectangularH3.DuetU2
end

/- U2Pair77 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Pack77 (P d K l : ℕ) (R : Type) where
  s : Fin P → R
  v : Fin P → R
  Y : Fin P → Fin K → R
  z : Fin P → Fin l → R
  W : Fin d → Fin P → R

namespace Pack77
variable {R T : Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def map (F : R → T) (A : Pack77 P d K l R) : Pack77 P d K l T :=
  ⟨F ∘ A.s,F ∘ A.v,fun i=>F ∘ A.Y i,fun i=>F ∘ A.z i,fun i=>F ∘ A.W i⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def cut (hx : x ≤ K) (hm : m ≤ l) (A : Pack77 P d K l R) : Pack77 P d x m R :=
  ⟨A.s,A.v,fun i=>A.Y i ∘ Fin.castLE hx,fun i=>A.z i ∘ Fin.castLE hm,A.W⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pad (K l : ℕ) (A : Pack77 P d x m ℂ) : Pack77 P d K l ℂ :=
  ⟨A.s,A.v,fun i j=>if h:j.val<x then A.Y i ⟨_,h⟩ else 0,
    fun i j=>if h:j.val<m then A.z i ⟨_,h⟩ else 0,A.W⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cut_pad (hx:x≤K) (hm:m≤l) (A: Pack77 P d x m ℂ) :
    (A.pad K l).cut hx hm=A := by
  cases A
  simp [cut,pad,Function.comp_def]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Keys (P d K l : ℕ) :=
  Fin P ⊕ Fin P ⊕ Fin P × Fin K ⊕ Fin P × Fin l ⊕ Fin d × Fin P

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def code (A: Pack77 P d K l R) : Keys P d K l → R :=
  Sum.elim A.s (Sum.elim A.v (Sum.elim (Function.uncurry A.Y)
    (Sum.elim (Function.uncurry A.z) (Function.uncurry A.W))))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def build (F: Keys P d K l → R) : Pack77 P d K l R :=
  ⟨fun i=>F (.inl i),fun i=>F (.inr (.inl i)),
   fun i j=>F (.inr (.inr (.inl (i,j)))), fun i j=>F (.inr (.inr (.inr (.inl (i,j))))),
   fun i j=>F (.inr (.inr (.inr (.inr (i,j)))))⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def templ (ι: Keys P d K l → σ) : Pack77 P d K l (MvPolynomial σ ℂ) :=
  build (fun i=>MvPolynomial.X (ι i))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem specialize (ι: Keys P d K l → σ) (f:σ→ℂ) :
    (templ ι).map (MvPolynomial.eval f) = build (f ∘ ι) := by
  simp [map,templ,build,Function.comp_def]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Col (P d : ℕ) := Fin P ⊕ Fin P × Fin d

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def cols (A: Pack77 P d K l ℂ) := famCols (le_refl P) A.s A.v A.Y A.z A.W
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def group (A: Pack77 P d K l ℂ) (c:Fin P→ℂ) :=
  family69 (le_refl P) A.s A.v c A.Y A.z (span ℂ (Set.range A.W))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def poly (A: Pack77 P d K l (MvPolynomial σ ℂ)) :=
  famColsP (le_refl P) A.s A.v A.Y A.z A.W

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def joint (A: Pack77 P d K l (MvPolynomial σ ℂ)) (B: Pack77 Q e K l (MvPolynomial σ ℂ)) :
    Matrix (Fin K × Fin l) (Col P d ⊕ Col Q e) (MvPolynomial σ ℂ) :=
  Matrix.of fun ab i=>Sum.elim A.poly B.poly i ab

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem scaled {ι V:Type} [AddCommGroup V] [Module ℂ V] (v:ι→V) (c:ι→ℂ)
    (hc:∀i,c i≠0) :
    span ℂ (Set.range fun i=>c i • v i) = span ℂ (Set.range v) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact smul_mem _ _ (subset_span ⟨i,rfl⟩)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h:c i • v i ∈ span ℂ (Set.range fun i=>c i • v i):=subset_span ⟨i,rfl⟩
  have t:=smul_mem _ (c i)⁻¹ h
  rw [inv_smul_smul₀ (hc i)] at t
  exact t

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pair_span (A: Pack77 P d K l ℂ) (B:Pack77 Q e K l ℂ) (c:Fin P→ℂ) (c':Fin Q→ℂ) :
    span ℂ (Set.range (Sum.elim A.cols B.cols))=span ℂ (A.group c ∪ B.group c'):=by
  have u : Set.range (Sum.elim A.cols B.cols) = Set.range A.cols ∪ Set.range B.cols := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i=> exact .inl ⟨i,rfl⟩
      | inr i=> exact .inr ⟨i,rfl⟩
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr i,rfl⟩
  rw [u,span_union,span_union]
  exact congrArg₂ (· ⊔ ·) (span_famCols _ _ _ c _ _ _) (span_famCols _ _ _ c' _ _ _)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rank_eval (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (u:σ→ℂ) (ha:Function.Injective (A.map (MvPolynomial.eval u)).s)
    (hb:Function.Injective (B.map (MvPolynomial.eval u)).s) (c:Fin P→ℂ) (c':Fin Q→ℂ) :
    ((joint A B).map (MvPolynomial.eval u)).rank =
      finrank ℂ (span ℂ ((A.map (MvPolynomial.eval u)).group c ∪ (B.map (MvPolynomial.eval u)).group c')):=by
  let a:=A.map (MvPolynomial.eval u)
  let b:=B.map (MvPolynomial.eval u)
  let v:=Sum.elim a.cols b.cols
  let f : Col P d ⊕ Col Q e → ℂ := Sum.elim (colScale a.s) (colScale b.s)
  have nz:∀i,f i≠0:=by
    rintro (i|i)
    · exact colScale_ne_zero a.s ha i
    exact colScale_ne_zero b.s hb i
  have eq : (joint A B).map (MvPolynomial.eval u) =
      Matrix.of (fun (ab:Fin K × Fin l) i=>(f i • v i) ab.1 ab.2) := by
    ext ab i
    cases i with
    | inl i=>exact eval_famColsP _ A.s A.v A.Y A.z A.W u ha i ab
    | inr i=>exact eval_famColsP _ B.s B.v B.Y B.z B.W u hb i ab
  rw [eq,rank_of_cols,scaled v f nz,pair_span a b c c']

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Generic78 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Dense78 (p:(σ→ℂ)→Prop) : Prop :=
  ∃ f:MvPolynomial σ ℂ, f ≠ 0 ∧ ∀ u:σ→ℂ, MvPolynomial.eval u f≠0→p u

namespace Dense78
variable {p q:(σ→ℂ)→Prop}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem all (h:∀u,p u) : Dense78 p :=
  ⟨1,one_ne_zero,fun u _=>h u⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem both (a:Dense78 p) (b:Dense78 q) : Dense78 fun u=>p u ∧ q u:=by
  obtain ⟨f,hf,ap⟩:=a
  obtain ⟨g,hg,bq⟩:=b
  refine ⟨f*g,mul_ne_zero hf hg,fun u h=>?_⟩
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨ap u h.1,bq u h.2⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem imp (a:Dense78 p) (h:∀u,p u→q u) : Dense78 q:=by
  obtain ⟨f,hf,ap⟩:=a
  exact ⟨f,hf,fun u hu=>h u (ap u hu)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem family {ι:Type} [Fintype ι] {r:ι→(σ→ℂ)→Prop} (a:∀i,Dense78 (r i)):
    Dense78 fun u=>∀i,r i u:=by
  classical
  suffices aux:∀s:Finset ι,Dense78 fun u=>∀i∈s,r i u from
    (aux .univ).imp fun _ h i=>h i (Finset.mem_univ _)
  intro s
  induction s using Finset.induction_on with
  | empty=>exact all (by simp)
  | @insert i s _ ih=>
    exact ((a i).both ih).imp (by simp)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem point (a:Dense78 p) : ∃u,p u:=by
  obtain ⟨f,hf,ap⟩:=a
  obtain ⟨u,h⟩:=exists_eval_ne_zero_finset {f} (by simpa using hf)
  exact ⟨u,ap u (h f (Finset.mem_singleton_self _))⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nz (f:MvPolynomial σ ℂ) (x:σ→ℂ) (h:MvPolynomial.eval x f≠0) :
    Dense78 fun u=>MvPolynomial.eval u f≠0:=
  ⟨f,fun z=>h (by rw [z,map_zero]),fun _ a=>a⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem inject {ι:Type} [Fintype ι] (g:ι→MvPolynomial σ ℂ) (x:σ→ℂ)
    (h:Function.Injective fun i=>MvPolynomial.eval x (g i)) :
    Dense78 fun u=>Function.Injective fun i=>MvPolynomial.eval u (g i):=by
  have step : ∀i j,Dense78 fun u:σ→ℂ=>MvPolynomial.eval u (g i)=MvPolynomial.eval u (g j)→i=j:=by
    intro i j
    by_cases e:i=j
    · exact all (fun _ _=>e)
    exact (nz (g i-g j) x (by rw [map_sub];exact sub_ne_zero.mpr (fun v=>e (h v)))).imp
      fun _ hv z=>False.elim (hv (by rw [map_sub,z,sub_self]))
  exact (family (r:=fun i u=>∀j,MvPolynomial.eval u (g i)=MvPolynomial.eval u (g j)→i=j)
    (fun i=>family (r:=fun j u=>MvPolynomial.eval u (g i)=MvPolynomial.eval u (g j)→i=j)
      (step i))).imp fun _ a _ _ h=>a _ _ h

end Dense78

namespace Pack77

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem basis_W (W:Submodule ℂ (Fin P→ℂ)) (h:finrank ℂ W=d) :
    ∃b:Fin d→Fin P→ℂ,span ℂ (Set.range b)=W:=by
  let B:Basis (Fin d) ℂ W:=(Module.finBasis ℂ W).reindex (finCongr h)
  refine ⟨W.subtype ∘ B,?_⟩
  rw [Set.range_comp,←Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Attain (A:Pack77 P d K l (MvPolynomial σ ℂ)) :=
  ∀a:Pack77 P d K l ℂ, ∃u:σ→ℂ,A.map (MvPolynomial.eval u)=a

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Proper (A:Pack77 P d K l ℂ):Prop :=
  Function.Injective A.s ∧ LinearIndependent ℂ A.W

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem proper (A:Pack77 P d K l (MvPolynomial σ ℂ)) (att:A.Attain) (hd:d≤P):
    Dense78 fun u=> (A.map (MvPolynomial.eval u)).Proper:=by
  let a:Pack77 P d K l ℂ:=⟨fun i=>(i.val:ℂ),0,0,0,fun i j=>if Fin.castLE hd i=j then 1 else 0⟩
  obtain ⟨x,hx⟩:=att a
  have hs:Function.Injective (A.map (MvPolynomial.eval x)).s := by
    rw [hx]
    intro i j he
    exact Fin.ext (Nat.cast_injective (R:=ℂ) he)
  have h1:Dense78 fun u=>Function.Injective (A.map (MvPolynomial.eval u)).s:=
    Dense78.inject A.s x hs
  let M:Matrix (Fin d) (Fin d) (MvPolynomial σ ℂ):=Matrix.of fun i j=>A.W i (Fin.castLE hd j)
  have mat (u:σ→ℂ) : (MvPolynomial.eval u) M.det =
      (Matrix.of fun i (j:Fin d)=>(A.map (MvPolynomial.eval u)).W i (Fin.castLE hd j)).det:=
    (det_map_eval _ _).symm
  have nz:MvPolynomial.eval x M.det≠0:=by
    rw [mat,hx]
    have eq : (Matrix.of fun i (j:Fin d)=>a.W i (Fin.castLE hd j))=1:=by
      ext i j
      simp [a,Matrix.one_apply,Fin.ext_iff]
    rw [eq,Matrix.det_one]
    exact one_ne_zero
  refine (h1.both (Dense78.nz M.det x nz)).imp fun u hh=>⟨hh.1,?_⟩
  have ne:=hh.2
  rw [mat] at ne
  let N:=Matrix.of fun i (j:Fin d)=>(A.map (MvPolynomial.eval u)).W i (Fin.castLE hd j)
  have li:=Matrix.linearIndependent_rows_of_det_ne_zero (A:=N) ne
  let pr:(Fin P→ℂ)→ₗ[ℂ](Fin d→ℂ):=LinearMap.funLeft ℂ ℂ (Fin.castLE hd)
  exact LinearIndependent.of_comp pr li

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Simul79 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}

namespace Pack77
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def dimension (A:Pack77 P d K l ℂ) (B:Pack77 Q e K l ℂ) :=
  finrank ℂ (span ℂ (A.group 0 ∪ B.group 0))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def JointAttain (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ)) :=
  ∀(a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ), ∃u:σ→ℂ,
    A.map (MvPolynomial.eval u)=a ∧ B.map (MvPolynomial.eval u)=b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Achieved (P d Q e x m n:ℕ):Prop :=
  ∃ (a:Pack77 P d x m ℂ) (b:Pack77 Q e x m ℂ),
     Function.Injective a.s ∧ Function.Injective b.s ∧ n ≤ dimension a b

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem bound {n:ℕ} (h:Achieved P d Q e x m n) : n ≤ x*m:=by
  obtain ⟨a,b,_,_,hn⟩:=h
  have hle:=Submodule.finrank_le (span ℂ (a.group 0 ∪ b.group 0))
  exact hn.trans (by simpa [dimension,finrank_pi_fintype] using hle)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem realize {n:ℕ} (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (att:JointAttain A B) (hx:x≤K) (hm:m≤l) (h:Achieved P d Q e x m n) :
    Dense78 fun u:σ→ℂ=>n≤((joint (A.cut hx hm) (B.cut hx hm)).map (MvPolynomial.eval u)).rank:=by
  obtain ⟨a,b,sa,sb,ab⟩:=h
  obtain ⟨u,hu,gu⟩:=att (a.pad K l) (b.pad K l)
  have fa : (A.cut hx hm).map (MvPolynomial.eval u)=a :=
    congrArg (cut hx hm) hu |>.trans (cut_pad hx hm a)
  have fb : (B.cut hx hm).map (MvPolynomial.eval u)=b :=
    congrArg (cut hx hm) gu |>.trans (cut_pad hx hm b)
  apply minor_of_genericRankGE
  apply genericRankGE_of_point _ u
  rw [rank_eval _ _ u (by rw [fa];exact sa) (by rw [fb];exact sb) 0 0,fa,fb]
  exact ab

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Uniform (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ):Prop :=
  a.Proper ∧ b.Proper ∧
  ∀{x m n:ℕ} (hx:x≤K) (hm:m≤l), Achieved P d Q e x m n →
    n≤dimension (a.cut hx hm) (b.cut hx hm)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Test (K l:ℕ):=Fin (K+1) × Fin (l+1) × Fin (K*l+1)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Passed (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (t:Test K l) (u:σ→ℂ):Prop :=
  Achieved P d Q e t.1 t.2.1 t.2.2 →
    t.2.2.val ≤ ((joint (A.cut (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ t.2.1.isLt))
      (B.cut (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ t.2.1.isLt))).map (MvPolynomial.eval u)).rank

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem general (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (att:JointAttain A B) (hd:d≤P) (he:e≤Q):
    Dense78 fun u:σ→ℂ=>Uniform (A.map (MvPolynomial.eval u)) (B.map (MvPolynomial.eval u)):=by
  have hA : A.Attain:=by
    intro a
    obtain ⟨u,hu,_⟩:=att a ⟨0,0,0,0,0⟩
    exact ⟨u,hu⟩
  have hB : B.Attain:=by
    intro b
    obtain ⟨u,_,hu⟩:=att ⟨0,0,0,0,0⟩ b
    exact ⟨u,hu⟩
  have h:∀t:Test K l,Dense78 (Passed A B t):=by
    intro t
    by_cases h:Achieved P d Q e t.1 t.2.1 t.2.2
    · exact (realize A B att (Nat.le_of_lt_succ t.1.isLt) (Nat.le_of_lt_succ t.2.1.isLt)
        h).imp fun _ hh _=>hh
    exact Dense78.all fun _ hh=>(h hh).elim
  refine (((proper A hA hd).both (proper B hB he)).both (Dense78.family h)).imp ?_
  intro u h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro x m n hx hm hn
  have hn':n≤K*l:=(bound hn).trans (Nat.mul_le_mul hx hm)
  let t:Test K l:= (⟨x,by omega⟩,⟨m,by omega⟩,⟨n,by omega⟩)
  have f:n≤((joint (A.cut hx hm) (B.cut hx hm)).map (MvPolynomial.eval u)).rank:=h.2 t hn
  rw [rank_eval (A.cut hx hm) (B.cut hx hm) u h.1.1.1 h.1.2.1 0 0] at f
  exact f

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem simultaneous (hd:d≤P) (he:e≤Q) (K l:ℕ) :
    ∃ (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ), Uniform a b:=by
  let V:=Keys P d K l ⊕ Keys Q e K l
  let A:Pack77 P d K l (MvPolynomial V ℂ):=templ Sum.inl
  let B:Pack77 Q e K l (MvPolynomial V ℂ):=templ Sum.inr
  have att:JointAttain A B:=by
    intro a b
    refine ⟨Sum.elim a.code b.code,?_,?_⟩
    · rw [show A=templ Sum.inl from rfl,specialize]
      rfl
    rw [show B=templ Sum.inr from rfl,specialize]
    rfl
  obtain ⟨u,h⟩:=(general A B att hd he).point
  exact ⟨_,_,h⟩

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Joint80 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}

namespace Pack77

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dimension_eq (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ)
    (c:Fin P→ℂ) (c':Fin Q→ℂ) :
    dimension a b = finrank ℂ (span ℂ (a.group c ∪ b.group c')):=by
  unfold dimension
  rw [← pair_span a b 0 0,pair_span a b c c']

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem from_spaces {n:ℕ} {s v c:Fin P→ℂ} {s' v' c':Fin Q→ℂ}
    {Y:Fin P→Fin x→ℂ} {Y':Fin Q→Fin x→ℂ} {z:Fin P→Fin m→ℂ} {z':Fin Q→Fin m→ℂ}
    {W:Submodule ℂ (Fin P→ℂ)} {W':Submodule ℂ (Fin Q→ℂ)}
    (hs:Function.Injective s) (hw:finrank ℂ W=d) (hs':Function.Injective s') (hw':finrank ℂ W'=e)
    (hr:n≤finrank ℂ (span ℂ (family69 (le_refl P) s v c Y z W ∪
        family69 (le_refl Q) s' v' c' Y' z' W'))) :
    Achieved P d Q e x m n:=by
  obtain ⟨t,ht⟩:=basis_W W hw
  obtain ⟨t',ht'⟩:=basis_W W' hw'
  refine ⟨⟨s,v,Y,z,t⟩,⟨s',v',Y',z',t'⟩,hs,hs',?_⟩
  rw [dimension_eq _ _ c c']
  rw [←ht,←ht'] at hr
  exact hr

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem split (hp:d+1≤P) (hq:e+1≤Q) (v w m:ℕ):
    Achieved P d Q e (v+w) m (Abound v m P (d+1)+Abound w m Q (e+1)):=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hs,hw,hs',hw',hr⟩:=jsplit_realized (v:=v) (w:=w) (l:=m) hp hq
  exact from_spaces hs hw hs' hw' hr

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Uniform.split_all {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ}
    (h:Uniform a b) (hp:d+1≤P) (hq:e+1≤Q) {v w:ℕ}
    (hx:v+w≤K) (hm:m≤l) (c:Fin P→ℂ) (c':Fin Q→ℂ) :
    Abound v m P (d+1)+Abound w m Q (e+1) ≤
      finrank ℂ (span ℂ ((a.cut hx hm).group c ∪ (b.cut hx hm).group c')):=by
  rw [←dimension_eq]
  exact h.2.2 hx hm (split hp hq v w m)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem joint_all (hp:d+1≤P) (hq:e+1≤Q) (K l:ℕ) :
    ∃ (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ),
      a.Proper ∧ b.Proper ∧
      ∀ (v w m:ℕ) (hx:v+w≤K) (hm:m≤l) (c:Fin P→ℂ) (c':Fin Q→ℂ),
      Abound v m P (d+1)+Abound w m Q (e+1) ≤
      finrank ℂ (span ℂ ((a.cut hx hm).group c ∪ (b.cut hx hm).group c')):=by
  obtain ⟨a,b,h⟩:=simultaneous (by omega:d≤P) (by omega:e≤Q) K l
  exact ⟨a,b,h.1,h.2.1,fun _ _ _ hx hm=>h.split_all hp hq hx hm⟩

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Move81 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}

section
variable {V V':Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V']

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem smaller81 (A:Submodule ℂ V) {n:ℕ} (hn:n≤finrank ℂ A):
    ∃ B:Submodule ℂ V,B≤A ∧ finrank ℂ B=n:=by
  let u : Fin n ↪ Fin (finrank ℂ A):=Fin.castLEEmb hn
  let b:=Module.finBasis ℂ A
  have hb:LinearIndependent ℂ (A.subtype ∘ (b ∘ u)) :=
    (b.linearIndependent.comp u u.injective).map' _ (LinearMap.ker_eq_bot.mpr A.injective_subtype)
  refine ⟨span ℂ (Set.range (A.subtype ∘ (b ∘ u))),span_le.mpr ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (b (u i)).property
  rw [finrank_span_eq_card hb,Fintype.card_fin]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem move81 (A B:Submodule ℂ V) (h:finrank ℂ A=finrank ℂ B) :
    ∃g:V≃ₗ[ℂ]V, A.map g.toLinearMap=B:=by
  let f:=LinearEquiv.ofFinrankEq A B h
  obtain ⟨g,hg⟩:=Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g,?_⟩
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact (hg ⟨v,hv⟩) ▸ (f ⟨v,hv⟩).property
  intro v hv
  obtain ⟨w,hw⟩:=f.surjective ⟨v,hv⟩
  exact ⟨w,w.property,(hg w).symm.trans (congrArg Subtype.val hw)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cross81 (A B:Submodule ℂ V):
    ∃g:V≃ₗ[ℂ]V, finrank ℂ ↥(A ⊓ B.map g.toLinearMap) ≤ finrank ℂ A+finrank ℂ B-finrank ℂ V:=by
  obtain ⟨C,hC⟩:=A.exists_isCompl
  obtain ⟨B',b,bh⟩:=smaller81 B (min_le_left (finrank ℂ B) (finrank ℂ C))
  obtain ⟨C',c,ch⟩:=smaller81 C (min_le_right (finrank ℂ B) (finrank ℂ C))
  obtain ⟨g,hg⟩:=move81 B' C' (bh.trans ch.symm)
  refine ⟨g,?_⟩
  have cc:C'≤B.map g.toLinearMap:=hg ▸ Submodule.map_mono (f:=g.toLinearMap) b
  have ds: A ⊓ C'=⊥:=(hC.disjoint.mono_right c).eq_bot
  have h1:=Submodule.finrank_sup_add_finrank_inf_eq A C'
  rw [ds,finrank_bot] at h1
  have h2:=Submodule.finrank_mono (sup_le_sup_left cc A)
  have h3:=Submodule.finrank_sup_add_finrank_inf_eq A (B.map g.toLinearMap)
  rw [LinearEquiv.finrank_map_eq] at h3
  have h4:=Submodule.finrank_add_eq_of_isCompl hC
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem proj81 (F:V→ₗ[ℂ]V') (A:Submodule ℂ V):
    finrank ℂ (A.map F)+finrank ℂ ↥(A ⊓ LinearMap.ker F)=finrank ℂ A:=by
  have h:=LinearMap.finrank_range_add_finrank_ker (F.domRestrict A)
  rw [LinearMap.range_domRestrict] at h
  have hk:LinearMap.ker (F.domRestrict A)=(LinearMap.ker F).comap A.subtype:=by
    ext x
    rfl
  have h2:finrank ℂ ((LinearMap.ker F).comap A.subtype)=finrank ℂ ↥(A ⊓ LinearMap.ker F):=by
    rw [←map_comap_subtype]
    exact (Submodule.equivMapOfInjective A.subtype A.injective_subtype _).finrank_eq
  rwa [hk,h2] at h

end
end
end RectangularH3.U2Jan
end

/- U2Overlap82 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Tx82 (k l:ℕ):=Fin k → Fin l → ℂ
variable {v w u:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def strip82 (v l:ℕ):Tx82 (v+1) l →ₗ[ℂ] Tx82 v l :=
  LinearMap.funLeft ℂ (Fin l→ℂ) Fin.castSucc

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def spin82 (v:ℕ) (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)) :
    Tx82 v l ≃ₗ[ℂ] Tx82 v l where
  toFun y i:=g (y i)
  invFun z i:=g.symm (z i)
  left_inv y:=by funext i;exact g.symm_apply_apply _
  right_inv y:=by funext i;exact g.apply_symm_apply _
  map_add' y z:=by funext i;exact map_add g _ _
  map_smul' c y:=by funext i;exact map_smul g _ _

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def insert82 (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)) :
    (Fin (v+1)→ℂ)→ₗ[ℂ](Fin (u+1)→ℂ) where
  toFun y:=Fin.cons (y (Fin.last v)) (f (y ∘ Fin.castSucc))
  map_add' y z:=by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>
      simp only [Pi.add_apply,Fin.cons_succ]
      exact congrFun (map_add f (y ∘ Fin.castSucc) (z ∘ Fin.castSucc)) i
  map_smul' c y:=by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>
      simp only [Pi.smul_apply,Fin.cons_succ,RingHom.id_apply]
      exact congrFun (map_smul f c (y ∘ Fin.castSucc)) i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem insert_inj82 {f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)} (hf:Function.Injective f):
    Function.Injective (insert82 f):=by
  intro a b h
  have ht:f (a ∘ Fin.castSucc)=f (b ∘ Fin.castSucc):=by
    funext i
    simpa only [insert82,LinearMap.coe_mk,AddHom.coe_mk,Fin.cons_succ] using congrFun h i.succ
  funext i
  cases i using Fin.lastCases with
  | last=>exact congrFun h 0
  | cast i=>exact congrFun (hf ht) i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def last82 (v l:ℕ) : Tx82 (v+1) l→ₗ[ℂ](Fin l→ℂ):=LinearMap.proj (Fin.last v)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def slice82 (A:Submodule ℂ (Tx82 (v+1) l)) :=
  (A ⊓ LinearMap.ker (strip82 v l)).map (last82 v l)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem slice_dim82 (A:Submodule ℂ (Tx82 (v+1) l)) :
    finrank ℂ (A.map (strip82 v l)) + finrank ℂ (slice82 A) ≤ finrank ℂ A:=by
  rw [←proj81 (strip82 v l) A]
  exact Nat.add_le_add_left (Submodule.finrank_map_le _ _) _

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def placed82 (A:Submodule ℂ (Tx82 (v+1) l)) (B:Submodule ℂ (Tx82 (w+1) l))
    (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)) :=
  A.map (rowMap (insert82 (embL v w))) ⊓
    (B.map (spin82 (w+1) g).toLinearMap).map (rowMap (insert82 (embR v w)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def after82 (u l:ℕ):Tx82 (u+1) l→ₗ[ℂ]Tx82 u l:=LinearMap.funLeft ℂ (Fin l→ℂ) Fin.succ

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem after_insert82 (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)) (y:Tx82 (v+1) l) :
    after82 u l (rowMap (insert82 f) y) = rowMap f (strip82 v l y):=by
  funext i j
  exact Fin.cons_succ (α:=fun _ : Fin (u+1)=>ℂ) (y (Fin.last v) j) (f fun t=>y t.castSucc j) i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem overlap82 (A:Submodule ℂ (Tx82 (v+1) l)) (B:Submodule ℂ (Tx82 (w+1) l))
    (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)) (t:Tx82 (v+w+1) l) (h:t∈placed82 A B g) :
    after82 (v+w) l t=0 ∧ t 0∈slice82 A ⊓ (slice82 B).map g.toLinearMap:=by
  obtain ⟨⟨y,hy,ey⟩,_,⟨z,hz,rfl⟩,ez⟩:=h
  have hh:after82 (v+w) l t=0:=by
    apply Submodule.disjoint_def.mp (range_rowMap_disjoint v w l)
    · rw [←ey,after_insert82];exact LinearMap.mem_range_self _ _
    rw [←ez,after_insert82];exact LinearMap.mem_range_self _ _
  refine ⟨hh,⟨y,⟨hy,?_⟩,?_⟩,⟨last82 w l z,⟨z,⟨hz,?_⟩,rfl⟩,?_⟩⟩
  · rw [←ey,after_insert82] at hh
    exact (rowMap_injective _ (embL_injective v w)) (hh.trans (map_zero _).symm)
  · rw [←ey];rfl
  · rw [←ez,after_insert82] at hh
    have h0:=rowMap_injective _ (embR_injective v w) (hh.trans (map_zero _).symm)
    change strip82 w l z=0
    funext i
    exact g.injective ((congrFun h0 i).trans (map_zero g).symm)
  rw [←ez];rfl

end
end RectangularH3.U2Jan
end

/- U2Fuse83 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem loss83 (A:Submodule ℂ (Tx82 (v+1) l)) (B:Submodule ℂ (Tx82 (w+1) l))
    (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)):
    finrank ℂ (placed82 A B g) ≤ finrank ℂ ↥(slice82 A ⊓ (slice82 B).map g.toLinearMap):=by
  let D:=placed82 A B g
  let F:D→ₗ[ℂ](Fin l→ℂ):=(LinearMap.proj 0).domRestrict D
  have inj:Function.Injective F:=by
    intro t t' h
    have e:=(overlap82 A B g _ t.property).1
    have e':=(overlap82 A B g _ t'.property).1
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero=>exact h
    | succ i=>exact congrFun (e.trans e'.symm) i
  have sub:LinearMap.range F ≤ slice82 A ⊓ (slice82 B).map g.toLinearMap:=by
    rintro _ ⟨t,rfl⟩
    exact (overlap82 A B g _ t.property).2
  exact (LinearMap.finrank_range_of_inj inj).symm.le.trans (finrank_mono sub)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
private theorem sum83 {A B C D x y p q l:ℕ} (h1:C+x≤A) (h2:D+y≤B) (h0:q≤x+y-l) (r:p+q=A+B): min (A+B) (C+D+l) ≤ p:=by omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fuse83 (A:Submodule ℂ (Tx82 (v+1) l)) (B:Submodule ℂ (Tx82 (w+1) l)):
    ∃g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ),
    min (finrank ℂ A+finrank ℂ B) (finrank ℂ (A.map (strip82 v l))+
      finrank ℂ (B.map (strip82 w l))+l) ≤
    finrank ℂ ↥(A.map (rowMap (insert82 (embL v w))) ⊔
      (B.map (spin82 (w+1) g).toLinearMap).map (rowMap (insert82 (embR v w)))):=by
  obtain ⟨g,hg⟩:=cross81 (slice82 A) (slice82 B)
  refine ⟨g,?_⟩
  rw [Module.finrank_pi,Fintype.card_fin] at hg
  have h0:=(loss83 A B g).trans hg
  unfold placed82 at h0
  have h1:=slice_dim82 A
  have h2:=slice_dim82 B
  let f:=rowMap (l:=l) (insert82 (embL v w))
  let f':=rowMap (l:=l) (insert82 (embR v w))
  have fi:Function.Injective f:=rowMap_injective _ (insert_inj82 (embL_injective v w))
  have fj:Function.Injective f':=rowMap_injective _ (insert_inj82 (embR_injective v w))
  have r:=Submodule.finrank_sup_add_finrank_inf_eq (A.map f) ((B.map (spin82 (w+1) g).toLinearMap).map f')
  rw [←(Submodule.equivMapOfInjective f fi A).finrank_eq,
      ←(Submodule.equivMapOfInjective f' fj _).finrank_eq,LinearEquiv.finrank_map_eq] at r
  exact sum83 h1 h2 h0 r

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem spin_tensor83 (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)) (y:Fin v→ℂ) (z:Fin l→ℂ):
    spin82 v g (tensor y z)=tensor y (g z):=by
  funext i
  exact map_smul g (y i) z

namespace Pack77

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def space (a:Pack77 P d K l ℂ):=span ℂ (a.group 0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def by_row (a:Pack77 P d K l ℂ) (f:(Fin K→ℂ)→ₗ[ℂ](Fin x→ℂ)):
    Pack77 P d x l ℂ:=⟨a.s,a.v,fun i=>f (a.Y i),a.z,a.W⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def by_col (a:Pack77 P d K l ℂ) (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)):
    Pack77 P d K l ℂ:=⟨a.s,a.v,a.Y,fun i=>g (a.z i),a.W⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem row_space (a:Pack77 P d K l ℂ) (f:(Fin K→ℂ)→ₗ[ℂ](Fin x→ℂ)):
    a.space.map (rowMap f)=(a.by_row f).space:=by
  unfold space
  rw [Submodule.map_span]
  apply le_antisymm
  · exact span_mono (family69_rowMap _ _ _ _ _ _ _ _)
  apply span_mono
  rintro _ (⟨h,rfl⟩|⟨h,t,ht,rfl⟩)
  · exact ⟨_,.inl ⟨h,rfl⟩,by rw [rowMap_tensor];rfl⟩
  refine ⟨_,.inr ⟨h,t,ht,rfl⟩,?_⟩
  rw [rowMap_tensor,map_sum]
  simp only [map_smul]
  rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem col_space (a:Pack77 P d K l ℂ) (g:(Fin l→ℂ)≃ₗ[ℂ](Fin l→ℂ)):
    a.space.map (spin82 K g).toLinearMap ≤ (a.by_col g).space:=by
  unfold space
  rw [Submodule.map_span]
  apply span_mono
  rintro _ ⟨_,(⟨h,rfl⟩|⟨h,t,ht,rfl⟩),rfl⟩
  · exact .inl ⟨h,spin_tensor83 g _ _⟩
  exact .inr ⟨h,t,ht,spin_tensor83 g _ _⟩

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Group84 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
namespace Pack77

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nil84 (a:Pack77 P d K l ℂ) (b:Pack77 0 0 K l ℂ):
    dimension a b=finrank ℂ a.space:=by
  have h:b.group 0=∅:=by
    ext t
    simp [group,family69]
  unfold dimension
  rw [h,Set.union_empty]
  rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem alone84 (hd:d+1≤P) (x l:ℕ):
    Achieved P d 0 0 x l (Abound x l P (d+1)):=by
  obtain ⟨s,v,c,Y,z,W,hs,hw,hr⟩:=abound_realized (x:=x) (l:=l) hd
  obtain ⟨t,ht⟩:=basis_W W hw
  let a:Pack77 P d x l ℂ:=⟨s,v,Y,z,t⟩
  let b:Pack77 0 0 x l ℂ:=⟨0,0,0,0,0⟩
  refine ⟨a,b,hs,fun i=>Fin.elim0 i,?_⟩
  rw [dimension_eq a b c 0,span_union]
  apply hr.trans
  apply Submodule.finrank_mono
  rw [←ht]
  exact le_sup_left

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem trunc84 (a:Pack77 P d (v+1) l ℂ):
    (a.cut (Nat.le_succ v) (le_refl l)).space=a.space.map (strip82 v l):=by
  let f:(Fin (v+1)→ℂ)→ₗ[ℂ](Fin v→ℂ):=LinearMap.funLeft ℂ ℂ Fin.castSucc
  change (a.by_row f).space = a.space.map (rowMap f)
  exact (row_space a f).symm

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem both84 (hp:d+1≤P) (v l:ℕ) :
    ∃a:Pack77 P d (v+1) l ℂ,Function.Injective a.s ∧
      Abound (v+1) l P (d+1) ≤ finrank ℂ a.space ∧
      Abound v l P (d+1) ≤ finrank ℂ (a.space.map (strip82 v l)):=by
  obtain ⟨a,b,h⟩:=simultaneous (show d≤P by omega) (show 0≤0 by decide) (v+1) l
  have h1:=h.2.2 le_rfl le_rfl (alone84 hp (v+1) l)
  have h2:=h.2.2 (Nat.le_succ v) le_rfl (alone84 hp v l)
  rw [nil84] at h1
  rw [nil84,trunc84] at h2
  exact ⟨a,h.1.1,h1,h2⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def merged84 (P d Q e v w l:ℕ):=
  min (Abound (v+1) l P (d+1)+Abound (w+1) l Q (e+1))
    (Abound v l P (d+1)+Abound w l Q (e+1)+l)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem merged (hp:d+1≤P) (hq:e+1≤Q) (v w l:ℕ):
    Achieved P d Q e (v+w+1) l (merged84 P d Q e v w l):=by
  obtain ⟨a,ha,a1,a0⟩:=both84 hp v l
  obtain ⟨b,hb,b1,b0⟩:=both84 hq w l
  obtain ⟨g,hg⟩:=fuse83 a.space b.space
  let i:=insert82 (embL v w)
  let j:=insert82 (embR v w)
  refine ⟨a.by_row i,(b.by_col g).by_row j,ha,hb,?_⟩
  unfold dimension
  rw [span_union]
  change _≤finrank ℂ ↥((a.by_row i).space ⊔ ((b.by_col g).by_row j).space)
  rw [←row_space,←row_space]
  refine (min_le_min (Nat.add_le_add a1 b1)
    (Nat.add_le_add_right (Nat.add_le_add a0 b0) l)).trans (hg.trans ?_)
  exact Submodule.finrank_mono (sup_le_sup le_rfl (Submodule.map_mono (b.col_space g)))

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Eq82Proof85 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
namespace Pack77

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Achieved.lower {n n':ℕ} (h:Achieved P d Q e x m n) (le:n'≤n):
    Achieved P d Q e x m n':=by
  obtain ⟨a,b,s,t,r⟩:=h
  exact ⟨a,b,s,t,le.trans r⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem value85 (x:ℕ) (hp:l≤P) (pay:P*d≤(P-3)*l):
    min (x*l) (P*d)≤Abound x l P d:=by
  unfold Abound
  split
  · rename_i h
    rcases h with rfl|rfl <;> simp
  split
  · rename_i h
    rw [min_eq_left hp]
    by_cases hx:x≤d
    · rw [min_eq_left hx]
      exact min_le_left _ _
    rw [min_eq_right (le_of_not_ge hx)]
    have he:P=l:=le_antisymm (h.resolve_right hx) hp
    rw [he,Nat.mul_comm d l]
    exact min_le_right _ _
  apply le_min (min_le_right _ _)
  rw [Nat.mul_comm l]
  have m:min (x*l) (P*d)≤min x (P-3)*l:=by
    rcases le_total x (P-3) with a|a
    · rw [min_eq_left a]
      exact min_le_left _ _
    rw [min_eq_right a]
    exact (min_le_right _ _).trans pay
  exact m.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem add85 {n n' a b c f:ℕ} (lo:v*l≤n) (hi:n≤(v+1)*l)
    (ha:min ((v+1)*l) n ≤ a) (hb:min ((w+1)*l) n'≤b)
    (hc:min (v*l) n≤c) (hf:min (w*l) n'≤f):
    min ((v+w+1)*l) (n+n')≤min (a+b) (c+f+l):=by
  rw [min_eq_right hi] at ha
  rw [min_eq_left lo] at hc
  simp only [Nat.add_mul,Nat.one_mul] at hi hb ⊢
  omega

/- 第24版の式 (82)。共有する座標が必要な場合も含む。 -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eq82_85 (hp:d+1≤P) (hq:e+1≤Q)
    (pl:l≤P) (ql:l≤Q) (pa:P*(d+1)≤(P-3)*l) (qa:Q*(e+1)≤(Q-3)*l) (x:ℕ):
    Achieved P d Q e x l (min (x*l) (P*(d+1)+Q*(e+1))):=by
  by_cases less:x*l≤P*(d+1)
  · have low:=value85 x pl pa
    rw [min_eq_left less] at low
    exact (split hp hq x 0 l).lower ((min_le_left _ _).trans (low.trans (Nat.le_add_right _ _)))
  let v:=P*(d+1)/l
  have hl:0<l:=by
    by_contra! h
    have he:l=0:=by omega
    simp [he] at less
  have vx:v<x:=(Nat.div_lt_iff_lt_mul hl).mpr (by omega)
  let w:=x-1-v
  have hx:x=v+w+1:=by unfold w;omega
  rw [hx]
  have lo:v*l≤P*(d+1):=Nat.div_mul_le_self _ _
  have hi:P*(d+1)≤(v+1)*l:=by
    have h:=Nat.mod_add_div (P*(d+1)) l
    have h':=Nat.mod_lt (P*(d+1)) hl
    rw [Nat.mul_comm l] at h
    unfold v
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact (merged hp hq v w l).lower (add85 lo hi (value85 _ pl pa)
    (value85 _ ql qa) (value85 _ pl pa) (value85 _ ql qa))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Uniform.eq82 {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ} (h:Uniform a b)
    (hp:d+1≤P) (hq:e+1≤Q) (hx:x≤K) (hm:m≤l)
    (pl:m≤P) (ql:m≤Q) (pa:P*(d+1)≤(P-3)*m) (qa:Q*(e+1)≤(Q-3)*m)
    (c:Fin P→ℂ) (c':Fin Q→ℂ):
    min (x*m) (P*(d+1)+Q*(e+1)) ≤
    finrank ℂ (span ℂ ((a.cut hx hm).group c ∪ (b.cut hx hm).group c')):=by
  rw [←dimension_eq]
  exact h.2.2 hx hm (eq82_85 hp hq pl ql pa qa x)

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Columns86 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def column86 (K:ℕ) (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)):Tx82 K v→ₗ[ℂ]Tx82 K u where
  toFun y i:=f (y i)
  map_add' y z:=by funext i;exact map_add f _ _
  map_smul' c y:=by funext i;exact map_smul f _ _

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem column_inj86 (K:ℕ) {f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)} (hf:Function.Injective f):
    Function.Injective (column86 K f):=by
  intro y z h
  funext i
  exact hf (congrFun h i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem column_ds86 (K v w:ℕ):
    Disjoint (LinearMap.range (column86 K (embL v w))) (LinearMap.range (column86 K (embR v w))):=by
  rw [Submodule.disjoint_def]
  rintro _ ⟨y,rfl⟩ ⟨z,h⟩
  funext i j
  refine Fin.addCases (fun q=>?_) (fun q=>?_) j
  · exact (congrFun (congrFun h i) (Fin.castAdd w q)).symm.trans
      (by simp [column86,embR,Fin.append_left])
  simp [column86,embL,Fin.append_right]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tensor86 (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)) (y:Fin K→ℂ) (z:Fin v→ℂ):
    column86 K f (tensor y z)=tensor y (f z):=by
  funext i
  exact map_smul f (y i) z

namespace Pack77
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def third (a:Pack77 P d K v ℂ) (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)):Pack77 P d K u ℂ :=
  ⟨a.s,a.v,a.Y,fun i=>f (a.z i),a.W⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem third_space (a:Pack77 P d K v ℂ) (f:(Fin v→ℂ)→ₗ[ℂ](Fin u→ℂ)):
    a.space.map (column86 K f)=(a.third f).space:=by
  unfold space
  rw [Submodule.map_span]
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨_,(⟨h,rfl⟩|⟨h,t,ht,rfl⟩),rfl⟩
    · exact .inl ⟨h,tensor86 f _ _⟩
    exact .inr ⟨h,t,ht,tensor86 f _ _⟩
  apply span_mono
  rintro _ (⟨h,rfl⟩|⟨h,t,ht,rfl⟩)
  · exact ⟨_,.inl ⟨h,rfl⟩,tensor86 f _ _⟩
  exact ⟨_,.inr ⟨h,t,ht,rfl⟩,tensor86 f _ _⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem single86 (hp:d+1≤P) (K l:ℕ):
    ∃a:Pack77 P d K l ℂ,Function.Injective a.s ∧ Abound K l P (d+1)≤finrank ℂ a.space:=by
  obtain ⟨a,b,h,_,r⟩:=alone84 hp K l
  rw [nil84] at r
  exact ⟨a,h,r⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cols86 (hp:d+1≤P) (hq:e+1≤Q) (x v w:ℕ):
    Achieved P d Q e x (v+w) (Abound x v P (d+1)+Abound x w Q (e+1)):=by
  obtain ⟨a,ha,ra⟩:=single86 hp x v
  obtain ⟨b,hb,rb⟩:=single86 hq x w
  refine ⟨a.third (embL v w),b.third (embR v w),ha,hb,?_⟩
  unfold dimension
  rw [span_union]
  change _≤finrank ℂ ↥((a.third _).space ⊔ (b.third _).space)
  rw [←third_space,←third_space]
  have ds:Disjoint (a.space.map (column86 x (embL v w))) (b.space.map (column86 x (embR v w))):=
    (column_ds86 x v w).mono (by rintro _ ⟨t,_,rfl⟩;exact ⟨t,rfl⟩) (by rintro _ ⟨t,_,rfl⟩;exact ⟨t,rfl⟩)
  have sr:=Submodule.finrank_sup_add_finrank_inf_eq (a.space.map (column86 x (embL v w)))
    (b.space.map (column86 x (embR v w)))
  rw [ds.eq_bot,finrank_bot,Nat.add_zero,
    ←(Submodule.equivMapOfInjective _ (column_inj86 x (embL_injective v w)) a.space).finrank_eq,
    ←(Submodule.equivMapOfInjective _ (column_inj86 x (embR_injective v w)) b.space).finrank_eq] at sr
  exact (Nat.add_le_add ra rb).trans sr.symm.le

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem small86 (hp:d+1≤P) (hq:e+1≤Q) (hx:x≤d+1) (hx':x≤e+1) (l:ℕ):
    Achieved P d Q e x l (x*min l (P+Q)):=by
  have aux {n p:ℕ} (h:x≤n) (k:ℕ):Abound x k p n=x*min k p:=by
    unfold Abound
    split
    · rename_i h0
      rcases h0 with rfl|rfl <;> simp
    rw [if_pos (Or.inr h),min_eq_left h]
  let i:=min l P
  have hi:i+(l-i)=l:=by unfold i;omega
  have h:=cols86 hp hq x i (l-i)
  rw [hi,aux hx,aux hx',←Nat.mul_add,show min i P + min (l-i) Q=min l (P+Q) by unfold i;omega] at h
  exact h

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Bound87 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
namespace Pack77
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Achieved.union {r s:ℕ} (ha:Achieved P d Q e x m r) (hb:Achieved P d Q e x m s) :
    Achieved P d Q e x m (max r s):=by
  rcases le_total r s with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Achieved.sup {ι:Type} (s:Finset ι) (f:ι→ℕ)
    (nil:Achieved P d Q e x m 0) (h:∀i∈s,Achieved P d Q e x m (f i)):
    Achieved P d Q e x m (s.sup f):=by
  classical
  induction s using Finset.induction_on with
  | empty=>exact nil
  | @insert i t _ ih=>
    rw [Finset.sup_insert]
    exact (h i (by simp)).union (ih (fun j hj=>h _ (Finset.mem_insert_of_mem hj)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def rows87 (P d Q e x m:ℕ) :=
  (Finset.range (x+1)).sup (fun v=>Abound v m P (d+1)+Abound (x-v) m Q (e+1))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def cols87 (P d Q e x m:ℕ) :=
  (Finset.range (m+1)).sup (fun v=>Abound x v P (d+1)+Abound x (m-v) Q (e+1))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def common87 (P d Q e x m:ℕ) :=
  (Finset.range x).sup (fun v=>merged84 P d Q e v (x-1-v) m)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def J87 (P d Q e x m:ℕ) :=
  max (max (rows87 P d Q e x m) (cols87 P d Q e x m))
    (max (common87 P d Q e x m)
      (if m≤P ∧ m≤Q ∧ P*(d+1)≤(P-3)*m ∧ Q*(e+1)≤(Q-3)*m
       then min (x*m) (P*(d+1)+Q*(e+1)) else 0))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem realizeJ87 (hp:d+1≤P) (hq:e+1≤Q) (x m:ℕ):
    Achieved P d Q e x m (J87 P d Q e x m):=by
  have nil:Achieved P d Q e x m 0:=(split hp hq x 0 m).lower (Nat.zero_le _)
  refine Achieved.union (Achieved.union ?_ ?_) (Achieved.union ?_ ?_)
  · refine Achieved.sup _ _ nil ?_
    intro i hi
    have hi':i≤x:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have t:=split hp hq i (x-i) m
    rw [Nat.add_sub_of_le hi'] at t
    exact t
  · refine Achieved.sup _ _ nil ?_
    intro i hi
    have hi':i≤m:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have t:=cols86 hp hq x i (m-i)
    rw [Nat.add_sub_of_le hi'] at t
    exact t
  · refine Achieved.sup _ _ nil ?_
    intro i hi
    have hi':i<x:=Finset.mem_range.mp hi
    have t:=merged hp hq i (x-1-i) m
    rw [show i+(x-1-i)+1=x by omega] at t
    exact t
  split
  · rename_i h
    exact eq82_85 hp hq h.1 h.2.1 h.2.2.1 h.2.2.2 x
  exact nil

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Uniform.bound87 {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ} (h:Uniform a b)
    (hp:d+1≤P) (hq:e+1≤Q) (hx:x≤K) (hm:m≤l):
    J87 P d Q e x m≤dimension (a.cut hx hm) (b.cut hx hm):=
  h.2.2 hx hm (realizeJ87 hp hq x m)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem joint87 (hp:d+1≤P) (hq:e+1≤Q) (K l:ℕ):
    ∃(a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ),
    a.Proper ∧ b.Proper ∧
    ∀ (x m:ℕ) (hx:x≤K) (hm:m≤l) (c:Fin P→ℂ) (c':Fin Q→ℂ),
    J87 P d Q e x m ≤ finrank ℂ (span ℂ ((a.cut hx hm).group c ∪ (b.cut hx hm).group c')):=by
  obtain ⟨a,b,h⟩:=simultaneous (show d≤P by omega) (show e≤Q by omega) K l
  refine ⟨a,b,h.1,h.2.1,fun _ _ hx hm c c'=>?_⟩
  rw [←dimension_eq]
  exact h.bound87 hp hq hx hm

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Extra88 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
section
variable {V:Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {s z n:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem extend88 (S:Submodule ℂ V) {I:Type} [Fintype I] [DecidableEq I]
    (D:I→Set V) (nz:∀i,(D i).Nonempty)
    (h:∀T:Finset I,n+T.card≤finrank ℂ ↥(S ⊔ T.sup (fun i=>span ℂ (D i))) + Fintype.card I):
    ∃f:I→V,(∀i,f i∈D i) ∧ n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range f)):=by
  let e:=finrank ℂ S+Fintype.card I-n
  have he:n≤finrank ℂ S+Fintype.card I:=by
    have h1:=h ∅
    rw [Finset.sup_empty,sup_bot_eq,Finset.card_empty,Nat.add_zero] at h1
    exact h1
  have test:∀T:Finset I,T.card≤finrank ℂ ((T.sup fun i=>span ℂ (D i)).map S.mkQ)+e:=by
    intro T
    have f:=finrank_map_mkQ_add S (T.sup fun i=>span ℂ (D i))
    rw [sup_comm] at f
    have ht:=h T
    unfold e
    omega
  obtain ⟨f,hf,hc⟩:=fill_slots S D nz e test
  refine ⟨f,hf,?_⟩
  have fs:=finrank_map_mkQ_add S (span ℂ (Set.range f))
  rw [sup_comm] at fs
  unfold e at hc
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem two88 (S A B:Submodule ℂ V)
    (h0:n≤finrank ℂ S+s+z)
    (ha:0<s→n≤finrank ℂ ↥(S ⊔ A)+z)
    (hb:0<z→n≤finrank ℂ ↥(S ⊔ B)+s)
    (hab:0<s→0<z→n≤finrank ℂ ↥(S ⊔ (A ⊔ B))):
    ∃f:Fin s ⊕ Fin z→V,(∀i,f (.inl i)∈A) ∧ (∀j,f (.inr j)∈B) ∧
      n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range f)):=by
  classical
  let D:Fin s ⊕ Fin z→Set V:=Sum.elim (fun _=>A) (fun _=>B)
  have nz:∀i,(D i).Nonempty:=by
    rintro (i|i)
    · exact ⟨0,A.zero_mem⟩
    exact ⟨0,B.zero_mem⟩
  suffices h:∀T:Finset (Fin s ⊕ Fin z),n+T.card≤finrank ℂ ↥(S ⊔ T.sup (fun i=>span ℂ (D i))) +
      Fintype.card (Fin s ⊕ Fin z) by
    obtain ⟨f,hf,hc⟩:=extend88 S D nz h
    exact ⟨f,fun i=>hf (.inl i),fun j=>hf (.inr j),hc⟩
  intro T
  let U:=T.sup fun i=>span ℂ (D i)
  have ht:=T.card_le_univ
  simp only [Fintype.card_sum,Fintype.card_fin] at ht ⊢
  change n+T.card≤finrank ℂ ↥(S ⊔ U)+(s+z)
  have first (i:Fin s) (hi:Sum.inl i∈T) : A≤U:=by
    have h:=Finset.le_sup (f:=fun k=>span ℂ (D k)) hi
    exact (show A≤span ℂ (D (.inl i)) from fun _ a=>subset_span a).trans h
  have second (j:Fin z) (hj:Sum.inr j∈T) : B≤U:=by
    have h:=Finset.le_sup (f:=fun k=>span ℂ (D k)) hj
    exact (show B≤span ℂ (D (.inr j)) from fun _ a=>subset_span a).trans h
  by_cases a:∃i:Fin s,Sum.inl i∈T
  · obtain ⟨i,hi⟩:=a
    by_cases b:∃j:Fin z,Sum.inr j∈T
    · obtain ⟨j,hj⟩:=b
      have h:=(hab (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt j.isLt)).trans
        (Submodule.finrank_mono (sup_le_sup_left (sup_le (first i hi) (second j hj)) S))
      omega
    have hs:T.card≤s:=by
      let f:Fin s↪Fin s ⊕ Fin z:=⟨Sum.inl,Sum.inl_injective⟩
      have sub:T⊆Finset.univ.map f:=by
        rintro (i|j) hij
        · exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
        exact (b ⟨j,hij⟩).elim
      simpa using Finset.card_le_card sub
    have h:=(ha (Nat.zero_lt_of_lt i.isLt)).trans
      (Nat.add_le_add_right (Submodule.finrank_mono (sup_le_sup_left (first i hi) S)) z)
    omega
  by_cases b:∃j:Fin z,Sum.inr j∈T
  · obtain ⟨j,hj⟩:=b
    have hz:T.card≤z:=by
      let f:Fin z↪Fin s ⊕ Fin z:=⟨Sum.inr,Sum.inr_injective⟩
      have sub:T⊆Finset.univ.map f:=by
        rintro (i|j) hij
        · exact (a ⟨i,hij⟩).elim
        exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
      simpa using Finset.card_le_card sub
    have h:=(hb (Nat.zero_lt_of_lt j.isLt)).trans
      (Nat.add_le_add_right (Submodule.finrank_mono (sup_le_sup_left (second j hj) S)) s)
    omega
  have eq:T=∅:=by
    apply Finset.eq_empty_of_forall_notMem
    rintro (i|j) hij
    · exact a ⟨i,hij⟩
    exact b ⟨j,hij⟩
  have h:=Submodule.finrank_mono (show S≤S ⊔ U from le_sup_left)
  rw [eq,Finset.card_empty]
  omega

end
end
end RectangularH3.U2Jan
end

/- U2View89 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
namespace Pack77
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def view {R:Type} (a:Pack77 P d K l R) (i:Fin x↪Fin K) (j:Fin m↪Fin l):Pack77 P d x m R:=
  ⟨a.s,a.v,fun h=>a.Y h ∘ i,fun h=>a.z h ∘ j,a.W⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def lift89 (a:Pack77 P d x m ℂ) (i:Fin x↪Fin K) (j:Fin m↪Fin l):Pack77 P d K l ℂ:=
  ⟨a.s,a.v,fun h=>Function.extend i (a.Y h) 0,fun h=>Function.extend j (a.z h) 0,a.W⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem view_lift89 (a:Pack77 P d x m ℂ) (i:Fin x↪Fin K) (j:Fin m↪Fin l):
    (a.lift89 i j).view i j=a:=by
  cases a
  simp only [lift89,view,Function.comp_def,i.injective.extend_apply,j.injective.extend_apply]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem JointAttain.view89 {A:Pack77 P d K l (MvPolynomial σ ℂ)} {B:Pack77 Q e K l (MvPolynomial σ ℂ)}
    (att:JointAttain A B) (i:Fin x↪Fin K) (j:Fin m↪Fin l):
    JointAttain (A.view i j) (B.view i j):=by
  intro a b
  obtain ⟨u,hu,gu⟩:=att (a.lift89 i j) (b.lift89 i j)
  exact ⟨u,(congrArg (fun c=>view c i j) hu).trans (view_lift89 _ _ _),
    (congrArg (fun c=>view c i j) gu).trans (view_lift89 _ _ _)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Indices89 (K l:ℕ):=Σx:Fin (K+1),Σm:Fin (l+1),(Fin x↪Fin K) × (Fin m↪Fin l)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def All89 (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ):Prop:=
  ∀{x m:ℕ} (i:Fin x↪Fin K) (j:Fin m↪Fin l),Uniform (a.view i j) (b.view i j)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dense89 (A:Pack77 P d K l (MvPolynomial σ ℂ)) (B:Pack77 Q e K l (MvPolynomial σ ℂ))
    (att:JointAttain A B) (hd:d≤P) (he:e≤Q):
    Dense78 fun u:σ→ℂ=>All89 (A.map (MvPolynomial.eval u)) (B.map (MvPolynomial.eval u)):=by
  classical
  let test:Indices89 K l→(σ→ℂ)→Prop:=fun s u=>
    Uniform ((A.view s.2.2.1 s.2.2.2).map (MvPolynomial.eval u))
      ((B.view s.2.2.1 s.2.2.2).map (MvPolynomial.eval u))
  have h:∀s,Dense78 (test s):=fun s=>general _ _ (att.view89 s.2.2.1 s.2.2.2) hd he
  refine (Dense78.family h).imp ?_
  intro u ok x m i j
  have hx:x≤K:=by simpa using Fintype.card_le_of_injective _ i.injective
  have hm:m≤l:=by simpa using Fintype.card_le_of_injective _ j.injective
  exact ok ⟨⟨x,by omega⟩,⟨m,by omega⟩,i,j⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem templates89 (P d Q e K l:ℕ) :
    let V:=Keys P d K l ⊕ Keys Q e K l
    JointAttain (templ Sum.inl:Pack77 P d K l (MvPolynomial V ℂ))
      (templ Sum.inr:Pack77 Q e K l (MvPolynomial V ℂ)):=by
  intro V a b
  refine ⟨Sum.elim a.code b.code,?_,?_⟩ <;> rw [specialize] <;> rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem all89 (hd:d≤P) (he:e≤Q) (K l:ℕ):
    ∃a:Pack77 P d K l ℂ, ∃b:Pack77 Q e K l ℂ, All89 a b:=by
  obtain ⟨u,h⟩:=(dense89 _ _ (templates89 P d Q e K l) hd he).point
  exact ⟨_,_,h⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def combined (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ):=a.space ⊔ b.space

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem as_space (a:Pack77 P d K l ℂ) (b:Pack77 Q e K l ℂ):
    dimension a b=finrank ℂ (combined a b):=by
  unfold dimension
  rw [span_union]
  rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def keep89 (K:ℕ) (j:Fin m↪Fin l):Tx82 K l→ₗ[ℂ]Tx82 K m :=
  column86 K (LinearMap.funLeft ℂ ℂ j)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem All89.kept {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ} (h:All89 a b)
    (hd:d+1≤P) (he:e+1≤Q) (j:Fin m↪Fin l):
    J87 P d Q e K m≤finrank ℂ ((combined a b).map (keep89 K j)):=by
  have hr:=(h (.refl _) j).bound87 hd he le_rfl le_rfl
  rw [as_space] at hr
  unfold combined keep89
  rw [Submodule.map_sup,third_space,third_space]
  exact hr

end Pack77
end
end RectangularH3.U2Jan
end

/- U2Lines90 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def lineMap90 (K:ℕ) (i:Fin l):(Fin K→ℂ)→ₗ[ℂ]Tx82 K l where
  toFun y:=tensor y (Pi.single i 1)
  map_add' y z:=by funext a b; simp [tensor,add_mul]
  map_smul' c y:=by funext a b; simp [tensor,mul_assoc]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def line90 (K:ℕ) (i:Fin l):=LinearMap.range (lineMap90 K i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem line_dim90 (K:ℕ) (i:Fin l):finrank ℂ (line90 K i)=K:=by
  have inj:Function.Injective (lineMap90 K i):=by
    intro y z e
    funext a
    simpa [lineMap90,tensor] using congrFun (congrFun e a) i
  rw [line90,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem line_pair90 (K:ℕ) {i j:Fin l} (h:i≠j):
    finrank ℂ ↥(line90 K i ⊔ line90 K j)=2*K:=by
  have ds:Disjoint (line90 K i) (line90 K j):=by
    rw [Submodule.disjoint_def]
    rintro _ ⟨y,rfl⟩ ⟨z,hz⟩
    have hy:y=0:=by
      funext a
      simpa [lineMap90,tensor,Pi.single_eq_of_ne h] using (congrFun (congrFun hz a) i).symm
    rw [hy,map_zero]
  have t:=Submodule.finrank_sup_add_finrank_inf_eq (line90 K i) (line90 K j)
  rw [ds.eq_bot,finrank_bot,line_dim90,line_dim90] at t
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem remove90 (K:ℕ) (i:Fin l) (f:Fin m↪Fin l) (hf:∀j,f j≠i):
    line90 K i≤LinearMap.ker (keep89 K f):=by
  rintro _ ⟨y,rfl⟩
  rw [LinearMap.mem_ker]
  funext a j
  change y a*(Pi.single i 1:Fin l→ℂ) (f j)=0
  rw [Pi.single_eq_of_ne (hf j),mul_zero]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem add_ker90 {V V':Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (S D:Submodule ℂ V) (F:V→ₗ[ℂ]V') (h:D≤LinearMap.ker F):
    finrank ℂ D + finrank ℂ (S.map F) ≤ finrank ℂ ↥(S ⊔ D):=by
  rw [←proj81 F (S ⊔ D),add_comm (finrank ℂ D)]
  exact Nat.add_le_add (Submodule.finrank_mono (Submodule.map_mono le_sup_left))
    (Submodule.finrank_mono (le_inf le_sup_right h))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def low90 (m:ℕ):Fin (m+2):=0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def high90 (m:ℕ):Fin (m+2):=Fin.last (m+1)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def skipL90 (m:ℕ):Fin (m+1)↪Fin (m+2):=⟨Fin.succ,Fin.succ_injective _⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def skipH90 (m:ℕ):Fin (m+1)↪Fin (m+2):=⟨Fin.castSucc,Fin.castSucc_injective _⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def skip2_90 (m:ℕ):Fin m↪Fin (m+2):=⟨fun j=>j.castSucc.succ,
  (Fin.succ_injective _).comp (Fin.castSucc_injective _)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lines90 {a:Pack77 P d K (m+2) ℂ} {b:Pack77 Q e K (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q):
    let S:=combined a b
    let A:=line90 K (low90 m)
    let B:=line90 K (high90 m)
    J87 P d Q e K (m+2)≤finrank ℂ S ∧
    K + J87 P d Q e K (m+1)≤finrank ℂ ↥(S ⊔ A) ∧
    K + J87 P d Q e K (m+1)≤finrank ℂ ↥(S ⊔ B) ∧
    2*K + J87 P d Q e K m≤finrank ℂ ↥(S ⊔ (A ⊔ B)):=by
  intro S A B
  have lo:A≤LinearMap.ker (keep89 K (skipL90 m)):=remove90 _ _ _ (fun j=>Fin.succ_ne_zero _)
  have hi:B≤LinearMap.ker (keep89 K (skipH90 m)):=by
    apply remove90
    intro j eq
    have :=congrArg Fin.val eq
    simp [skipH90,high90] at this
    omega
  have both:A ⊔ B≤LinearMap.ker (keep89 K (skip2_90 m)):=by
    refine sup_le (remove90 K (low90 m) (skip2_90 m) (fun j=>Fin.succ_ne_zero j.castSucc)) ?_
    apply remove90
    intro j eq
    have :=congrArg Fin.val eq
    simp [skip2_90,high90] at this
    omega
  have ne:low90 m≠high90 m:=by simp [low90,high90,Fin.ext_iff]
  refine ⟨(h.kept hd he (.refl _)).trans (Submodule.finrank_map_le _ _),?_,?_,?_⟩
  · exact (Nat.add_le_add (line_dim90 K (low90 m)).symm.le
      (h.kept hd he (skipL90 m))).trans (add_ker90 S A _ lo)
  · exact (Nat.add_le_add (line_dim90 K (high90 m)).symm.le
      (h.kept hd he (skipH90 m))).trans (add_ker90 S B _ hi)
  exact (Nat.add_le_add (line_pair90 K ne).symm.le
    (h.kept hd he (skip2_90 m))).trans (add_ker90 S _ _ both)

end
end RectangularH3.U2Jan
end

/- U2Defect91 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77
variable {s z:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def cap91 (j k t s z:ℕ):ℕ:=
  min (j+s+z)
    (min (if 0<s+z then k+min s z else j+s+z)
         (if 0<s ∧ 0<z then t else j+s+z))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def gain91 (P d Q e K l s z:ℕ) :=
  max (J87 P d Q e K l)
    (cap91 (J87 P d Q e K l) (K+J87 P d Q e K (l-1)) (2*K+J87 P d Q e K (l-2)) s z)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def H91 (P d Q e K l s z:ℕ) :=K*l-gain91 P d Q e K l s z

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pay91 {j k t:ℕ} (s z:ℕ):
    cap91 j k t s z≤j+s+z ∧
    (0<s→cap91 j k t s z≤k+z) ∧
    (0<z→cap91 j k t s z≤k+s) ∧
    (0<s→0<z→cap91 j k t s z≤t):=by
  unfold cap91
  split_ifs <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Extra91 (s z:ℕ):=Fin s ⊕ Fin z
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def dir91 (m:ℕ) : Extra91 s z→Fin (m+2):=Sum.elim (fun _=>low90 m) (fun _=>high90 m)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def newColumn91 (m:ℕ) (y:Extra91 s z→Fin K→ℂ) (i:Extra91 s z):=
  lineMap90 K (dir91 m i) (y i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def added91 (a:Pack77 P d K (m+2) ℂ) (b:Pack77 Q e K (m+2) ℂ) (y:Extra91 s z→Fin K→ℂ) :=
  combined a b ⊔ span ℂ (Set.range (newColumn91 m y))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem add91 {a:Pack77 P d K (m+2) ℂ} {b:Pack77 Q e K (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q) (s z:ℕ) :
    ∃y:Extra91 s z→Fin K→ℂ, gain91 P d Q e K (m+2) s z≤finrank ℂ (added91 a b y):=by
  let J:=J87 P d Q e K
  let S:=combined a b
  let A:=line90 K (low90 m)
  let B:=line90 K (high90 m)
  obtain ⟨h0,h1,h2,h3⟩:=lines90 h hd he
  obtain ⟨q0,q1,q2,q3⟩:=pay91 (j:=J (m+2)) (k:=K+J (m+1)) (t:=2*K+J m) s z
  obtain ⟨f,fa,fb,fn⟩:=two88 S A B (q0.trans (Nat.add_le_add_right (Nat.add_le_add_right h0 s) z))
    (fun hs=>(q1 hs).trans (Nat.add_le_add_right h1 z))
    (fun hz=>(q2 hz).trans (Nat.add_le_add_right h2 s)) (fun hs hz=>(q3 hs hz).trans h3)
  have pick:∀i:Extra91 s z,∃y:Fin K→ℂ,lineMap90 K (dir91 m i) y=f i:=by
    rintro (i|j)
    · exact fa i
    exact fb j
  choose y hy using pick
  refine ⟨y,?_⟩
  have eq:newColumn91 m y=f:=funext hy
  unfold added91
  rw [eq]
  exact max_le (h0.trans (Submodule.finrank_mono le_sup_left)) fn

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem deficit91 {a:Pack77 P d K (m+2) ℂ} {b:Pack77 Q e K (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q) (s z:ℕ):
    ∃y:Extra91 s z→Fin K→ℂ, K*(m+2)-finrank ℂ (added91 a b y)≤H91 P d Q e K (m+2) s z:=by
  obtain ⟨y,hy⟩:=add91 h hd he s z
  exact ⟨y,Nat.sub_le_sub_left hy _⟩
end
end RectangularH3.U2Jan
end

/- U2Extend92 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77
variable {s z:ℕ}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem basis92 (S:Submodule ℂ (Tx82 x m)) :
    ∃b:Fin (finrank ℂ S)→Tx82 x m,span ℂ (Set.range b)=S:=by
  let B:=Module.finBasis ℂ S
  refine ⟨S.subtype ∘ B,?_⟩
  rw [Set.range_comp,←Submodule.map_span,B.span_eq,Submodule.map_top,Submodule.range_subtype]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem range92 {V I J:Type} (f:I→V) (g:J→V):
    Set.range (Sum.elim f g)=Set.range f ∪ Set.range g:=by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i=>exact .inl ⟨i,rfl⟩
    | inr i=>exact .inr ⟨i,rfl⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr i,rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem extra92 {I:Type} [Fintype I] (S:Submodule ℂ (Tx82 x m))
    (g:I→Fin x→Fin m→MvPolynomial σ ℂ) {n:ℕ} (t:σ→ℂ)
    (h:n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range (fun i a b=>MvPolynomial.eval t (g i a b))))):
    Dense78 fun u:σ→ℂ=>n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range (fun i a b=>MvPolynomial.eval u (g i a b)))):=by
  obtain ⟨f,hf⟩:=basis92 S
  let M:Matrix (Fin x × Fin m) (Fin (finrank ℂ S) ⊕ I) (MvPolynomial σ ℂ):=
    Matrix.of fun ab i=>Sum.elim (fun j=>MvPolynomial.C (f j ab.1 ab.2)) (fun j=>g j ab.1 ab.2) i
  have eq (u:σ→ℂ):(M.map (MvPolynomial.eval u)).rank=
      finrank ℂ ↥(S ⊔ span ℂ (Set.range (fun i a b=>MvPolynomial.eval u (g i a b)))):=by
    let v:=fun i a b=>MvPolynomial.eval u (g i a b)
    have he:M.map (MvPolynomial.eval u)=Matrix.of
        (fun (ab:Fin x × Fin m) i=>Sum.elim f v i ab.1 ab.2):=by
      ext ab i
      cases i with
      | inl i=>simp [M]
      | inr i=>rfl
    rw [he,rank_of_cols,range92,span_union,hf]
  have test:Dense78 fun u:σ→ℂ=>n≤(M.map (MvPolynomial.eval u)).rank:=
    minor_of_genericRankGE M (genericRankGE_of_point _ t (by rw [eq];exact h))
  exact test.imp fun u hu=>hu.trans (eq u).le

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def unpack92 (i:Fin x↪Fin K) (u:Extra91 s z × Fin K→ℂ) : Extra91 s z→Fin x→ℂ :=
  fun t k=>u (t,i k)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem under92 {a:Pack77 P d x (m+2) ℂ} {b:Pack77 Q e x (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q) (s z:ℕ) (i:Fin x↪Fin K):
    Dense78 fun u:Extra91 s z × Fin K→ℂ=>
      gain91 P d Q e x (m+2) s z≤finrank ℂ (added91 a b (unpack92 i u)):=by
  obtain ⟨y,hy⟩:=add91 h hd he s z
  let t:Extra91 s z × Fin K→ℂ:=fun p=>Function.extend i (y p.1) 0 p.2
  have h0:unpack92 i t=y:=by
    funext r k
    exact i.injective.extend_apply _ _ _
  let g:Extra91 s z→Fin x→Fin (m+2)→MvPolynomial (Extra91 s z × Fin K) ℂ:=
    fun r a b=>MvPolynomial.X (r,i a) * MvPolynomial.C ((Pi.single (dir91 m r) 1:Fin (m+2)→ℂ) b)
  have eq (u:Extra91 s z × Fin K→ℂ):
      (fun r j k=>MvPolynomial.eval u (g r j k))=newColumn91 m (unpack92 i u):=by
    funext r j k
    simp [g,newColumn91,lineMap90,tensor,unpack92]
  have h':gain91 P d Q e x (m+2) s z≤finrank ℂ ↥(combined a b ⊔ span ℂ
      (Set.range (fun r j k=>MvPolynomial.eval t (g r j k)))):=by
    rw [eq,h0]
    exact hy
  refine (extra92 _ g t h').imp ?_
  intro u hu
  rw [eq] at hu
  exact hu

end
end RectangularH3.U2Jan
end

/- U2All93 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77
variable {s z:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def read93 (i:Fin x↪Fin K) (m:ℕ):Tx82 K m→ₗ[ℂ]Tx82 x m :=
  LinearMap.funLeft ℂ (Fin m→ℂ) i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem read_added93 (a:Pack77 P d K (m+2) ℂ) (b:Pack77 Q e K (m+2) ℂ)
    (y:Extra91 s z→Fin K→ℂ) (i:Fin x↪Fin K):
    (added91 a b y).map (read93 i (m+2))=
      added91 (a.view i (.refl _)) (b.view i (.refl _)) (fun r=>y r ∘ i):=by
  let f:=LinearMap.funLeft ℂ ℂ (i:Fin x→Fin K)
  have eq:read93 i (m+2)=rowMap f:=rfl
  unfold added91 combined
  rw [eq,Submodule.map_sup,Submodule.map_sup,row_space,row_space,
    Submodule.map_span,←Set.range_comp]
  rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Pack77.All89.view93 {a:Pack77 P d K l ℂ} {b:Pack77 Q e K l ℂ} (h:All89 a b)
    (i:Fin x↪Fin K) (j:Fin m↪Fin l):All89 (a.view i j) (b.view i j):=by
  intro _ _ f g
  exact h (f.trans i) (g.trans j)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Tests93 (K:ℕ):=Σx:Fin (K+1),Fin x↪Fin K

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Profile93 (P d Q e K m s z:ℕ) (S:Submodule ℂ (Tx82 K (m+2))):Prop:=
  ∀{x:ℕ} (i:Fin x↪Fin K),
    x*(m+2)-finrank ℂ (S.map (read93 i (m+2)))≤H91 P d Q e x (m+2) s z

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dense93 {a:Pack77 P d K (m+2) ℂ} {b:Pack77 Q e K (m+2) ℂ}
    (h:All89 a b) (hd:d+1≤P) (he:e+1≤Q) (s z:ℕ):
    Dense78 fun u:Extra91 s z × Fin K→ℂ=>
      Profile93 P d Q e K m s z (added91 a b (Function.curry u)):=by
  classical
  let test:Tests93 K→(Extra91 s z × Fin K→ℂ)→Prop:=fun t u=>
    gain91 P d Q e t.1 (m+2) s z≤
      finrank ℂ ((added91 a b (Function.curry u)).map (read93 t.2 (m+2)))
  have ok:∀t,Dense78 (test t):=by
    intro t
    refine (under92 (h.view93 t.2 (.refl _)) hd he s z t.2).imp ?_
    intro u hu
    unfold test
    rw [read_added93]
    exact hu
  refine (Dense78.family ok).imp ?_
  intro u hu x i
  have hx:x≤K:=by simpa using Fintype.card_le_of_injective _ i.injective
  exact Nat.sub_le_sub_left (hu ⟨⟨x,by omega⟩,i⟩) _

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eq83_93 (hd:d+1≤P) (he:e+1≤Q) (K m s z:ℕ):
    ∃(a:Pack77 P d K (m+2) ℂ) (b:Pack77 Q e K (m+2) ℂ) (y:Extra91 s z→Fin K→ℂ),
      a.Proper ∧ b.Proper ∧ All89 a b ∧ Profile93 P d Q e K m s z (added91 a b y):=by
  obtain ⟨a,b,h⟩:=all89 (show d≤P by omega) (show e≤Q by omega) K (m+2)
  obtain ⟨u,hu⟩:=(dense93 h hd he s z).point
  have hs:=h (.refl _) (.refl _)
  exact ⟨a,b,Function.curry u,hs.1,hs.2.1,h,hu⟩

end
end RectangularH3.U2Jan
end

/- U2Free94 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77
variable {s z:ℕ}
variable {q:ℕ} {I:Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def unit94 {n:ℕ} (i:Fin n):Fin n→ℂ:=Pi.single i 1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def axis94 (l:ℕ) (f:Fin q↪Fin K) (p:Fin q × Fin l):=
  tensor (unit94 (f p.1)) (unit94 p.2)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ind94 (l:ℕ) (f:Fin q↪Fin K):
    LinearIndependent ℂ (axis94 l f):=by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have h:=congrFun (congrFun hc (f t.1)) t.2
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [Finset.sum_eq_single t] at h
  · simpa [axis94,tensor,unit94] using h
  · intro i _ ne
    by_cases e:i.1=t.1
    · have hn:t.2≠i.2:=fun z=>ne (Prod.ext e z.symm)
      simp [axis94,tensor,unit94,Pi.single_eq_of_ne hn]
    have hn:f t.1≠f i.1:=fun z=>e (f.injective z.symm)
    simp [axis94,tensor,unit94,Pi.single_eq_of_ne hn]
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def dirs94 (l:ℕ) (y:I→Fin K→ℂ) (r:I × Fin l):=tensor (y r.1) (unit94 r.2)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def free94 (l:ℕ) (y:I→Fin K→ℂ):=span ℂ (Set.range (dirs94 l y))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fillAxes94 (S:Submodule ℂ (Tx82 K l)) (i:Fin x↪Fin K) (f:Fin q↪Fin K)
    (sep:∀a b,i a≠f b) (j:Fin q↪I):
    ∃y:I→Fin K→ℂ, q*l+finrank ℂ (S.map (read93 i l))≤finrank ℂ ↥(S ⊔ free94 l y):=by
  let y:=Function.extend j (fun b=>unit94 (f b)) (fun _=>0)
  let D:=span ℂ (Set.range (axis94 l f))
  have sub:D≤free94 l y:=by
    apply span_mono
    rintro _ ⟨p,rfl⟩
    refine ⟨(j p.1,p.2),?_⟩
    unfold dirs94 axis94 y
    dsimp only
    rw [j.injective.extend_apply]
  have hD:finrank ℂ D=q*l:=by
    unfold D
    rw [finrank_span_eq_card (ind94 l f),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have ker:D≤LinearMap.ker (read93 i l):=by
    apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    change read93 i l (axis94 l f p)=0
    funext a k
    change unit94 (f p.1) (i a) * unit94 p.2 k=0
    rw [unit94,Pi.single_eq_of_ne (sep _ _),zero_mul]
  refine ⟨y,?_⟩
  rw [←hD]
  exact (add_ker90 S D _ ker).trans (Submodule.finrank_mono (sup_le_sup_left sub _))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem witness94 {S:Submodule ℂ (Tx82 K (m+2))}
    (h:Profile93 P d Q e K m s z S) (I:Type) [Fintype I]:
    ∃ y:I→Fin K→ℂ, K*(m+2)-finrank ℂ ↥(S ⊔ free94 (m+2) y)≤
      H91 P d Q e (K-Fintype.card I) (m+2) s z:=by
  let x:=K-Fintype.card I
  let q:=K-x
  have xk:x≤K:=Nat.sub_le _ _
  have add:x+q=K:=by unfold q;omega
  have qi:q≤Fintype.card I:=by unfold q x;omega
  let i:=Fin.castLEEmb xk
  let f:Fin q↪Fin K:=⟨fun b=>⟨x+b.val,by omega⟩,
    fun _ _ e=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  have sep:∀a b,i a≠f b:=by
    intro a b eq
    have hv:a.val=x+b.val:=congrArg Fin.val eq
    omega
  let j:Fin q↪I:=(Fin.castLEEmb qi).trans (Fintype.equivFin I).symm.toEmbedding
  obtain ⟨y,hy⟩:=fillAxes94 S i f sep j
  have hh:=h i
  refine ⟨y,?_⟩
  have eq:K*(m+2)=x*(m+2)+q*(m+2):=by rw [←Nat.add_mul,add]
  change _≤H91 P d Q e x (m+2) s z
  omega

end
end RectangularH3.U2Jan
end

/- U2Sweep95 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77
variable {s z:ℕ}
variable {I J:Type} [Fintype I] [Fintype J]

omit [Fintype I] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dense95 {S:Submodule ℂ (Tx82 K (m+2))}
    (h:Profile93 P d Q e K m s z S) (T:Finset I):
    Dense78 fun u:I × Fin K→ℂ=>
      K*(m+2)-finrank ℂ ↥(S ⊔ free94 (m+2) (fun i:T=>fun a=>u (i.val,a)))≤
      H91 P d Q e (K-T.card) (m+2) s z:=by
  classical
  obtain ⟨y,hy⟩:=witness94 h T
  rw [Fintype.card_coe] at hy
  let t:I × Fin K→ℂ:=fun p=>if hi:p.1∈T then y ⟨p.1,hi⟩ p.2 else 0
  have pick:(fun i:T=>fun a=>t (i.val,a))=y:=by
    funext i a
    simp [t,i.property]
  let g:(T × Fin (m+2))→Fin K→Fin (m+2)→MvPolynomial (I × Fin K) ℂ:=
    fun r a b=>MvPolynomial.X (r.1.val,a)*MvPolynomial.C (unit94 r.2 b)
  have eq (u:I × Fin K→ℂ):
      (fun r j k=>MvPolynomial.eval u (g r j k))=dirs94 (m+2) (fun i:T=>fun a=>u (i.val,a)):=by
    funext r j k
    simp [g,dirs94,tensor]
  let n:=K*(m+2)-H91 P d Q e (K-T.card) (m+2) s z
  have h':n≤finrank ℂ ↥(S ⊔ span ℂ (Set.range (fun r j k=>MvPolynomial.eval t (g r j k)))):=by
    rw [eq,pick]
    change n≤finrank ℂ ↥(S ⊔ free94 (m+2) y)
    unfold n
    omega
  refine (extra92 S g t h').imp ?_
  intro u hu
  rw [eq] at hu
  unfold n at hu
  unfold free94
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Sweep95 (P d Q e K m s z:ℕ) (S:Submodule ℂ (Tx82 K (m+2))) (y:I→Fin K→ℂ):Prop:=
  ∀T:Finset I,K*(m+2)-finrank ℂ ↥(S ⊔ free94 (m+2) (fun i:T=>y i.val))≤
    H91 P d Q e (K-T.card) (m+2) s z

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sweep95 {S:Submodule ℂ (Tx82 K (m+2))}
    (h:Profile93 P d Q e K m s z S) (I:Type) [Fintype I]:
    Dense78 fun u:I × Fin K→ℂ=>Sweep95 P d Q e K m s z S (Function.curry u):=by
  classical
  exact Dense78.family (r:=fun (T:Finset I) (u:I × Fin K→ℂ)=>
    K*(m+2)-finrank ℂ ↥(S ⊔ free94 (m+2) (fun i:T=>fun a=>u (i.val,a)))≤
      H91 P d Q e (K-T.card) (m+2) s z) (dense95 h)

variable [DecidableEq I]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def used95 (slots:J→Finset I) (T:Finset J):Finset I:=T.biUnion slots

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Cond95 (P d Q e K m s z:ℕ) (slots:J→Finset I):Prop:=
  ∀T:Finset J,H91 P d Q e (K-(used95 slots T).card) (m+2) s z ≤ Fintype.card J-T.card

omit [Fintype I] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fill95 {S:Submodule ℂ (Tx82 K (m+2))} {y:I→Fin K→ℂ}
    (h:Sweep95 P d Q e K m s z S y)
    (slots:J→Finset I) (cond:Cond95 P d Q e K m s z slots)
    (D:J→Set (Tx82 K (m+2))) (nz:∀j,(D j).Nonempty)
    (free:∀j,∀i∈slots j,∀k:Fin (m+2),tensor (y i) (unit94 k)∈span ℂ (D j)):
    ∃f:J→Tx82 K (m+2),(∀j,f j∈D j) ∧ S ⊔ span ℂ (Set.range f)=⊤:=by
  classical
  have cover:∀T:Finset J,K*(m+2)+T.card≤
      finrank ℂ ↥(S ⊔ T.sup (fun j=>span ℂ (D j)))+Fintype.card J:=by
    intro T
    let U:=used95 slots T
    have sub:free94 (m+2) (fun i:U=>y i.val)≤T.sup (fun j=>span ℂ (D j)):=by
      apply span_le.mpr
      rintro _ ⟨⟨i,k⟩,rfl⟩
      obtain ⟨j,hj,hi⟩:=Finset.mem_biUnion.mp i.property
      exact (Finset.le_sup (f:=fun j=>span ℂ (D j)) hj) (free j i hi k)
    have hw:=(h U).trans (cond T)
    have hdim:=Submodule.finrank_mono (sup_le_sup_left sub S)
    have :=T.card_le_univ
    exact (show ∀{a b c d e:ℕ}, a-b≤d-e→b≤c→e≤d→a+e≤c+d by intros;omega) hw hdim this
  obtain ⟨f,hf,h0⟩:=extend88 S D nz cover
  refine ⟨f,hf,Submodule.eq_top_of_finrank_eq ?_⟩
  have dim:finrank ℂ (Tx82 K (m+2))=K*(m+2):=by simp [Tx82,finrank_pi_fintype]
  exact le_antisymm (Submodule.finrank_le _) (dim.le.trans h0)
end
end RectangularH3.U2Jan
end

/- U2Group96 -/
section
open RectangularH3.DuetU2 Module Submodule Matrix
namespace RectangularH3.U2Jan
noncomputable section
variable {P Q K l d e x m : ℕ} {σ : Type}
variable {v w u:ℕ}
open Pack77
variable {s z:ℕ}
variable {I J G:Type}

section
variable [DecidableEq I] [DecidableEq G] [Fintype J]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def group96 (P d Q e K m s z:ℕ) (label:J→G) (free:G→Finset I):Prop:=
  ∀T:Finset G,H91 P d Q e (K-(T.biUnion free).card) (m+2) s z ≤
    Fintype.card J-(Finset.univ.filter (fun j=>label j∈T)).card

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem grouped96 (label:J→G) (free:G→Finset I)
    (cond:group96 P d Q e K m s z label free):
    Cond95 P d Q e K m s z (fun j=>free (label j)):=by
  intro T
  have hu:used95 (fun j=>free (label j)) T=(T.image label).biUnion free:=by
    ext i
    simp [used95]
  have hs:T⊆Finset.univ.filter (fun j=>label j∈T.image label):=by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem label hj⟩
  rw [hu]
  exact (cond _).trans (Nat.sub_le_sub_left (Finset.card_le_card hs) _)

end

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def allowed96 (y:I→Fin K→ℂ) (A:Finset I):=span ℂ (y '' (A:Set I))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pool96 (l:ℕ) (W:Submodule ℂ (Fin K→ℂ)):Set (Tx82 K l):=
  {t|∃y∈W,∃v:Fin l→ℂ,t=tensor y v}

section
variable [Fintype J] [DecidableEq I]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem select96 {S:Submodule ℂ (Tx82 K (m+2))} {y:I→Fin K→ℂ}
    (h:Sweep95 P d Q e K m s z S y)
    (slots:J→Finset I) (cond:Cond95 P d Q e K m s z slots):
    ∃(Y:J→Fin K→ℂ) (Z:J→Fin (m+2)→ℂ),(∀j,Y j∈allowed96 y (slots j)) ∧
      S ⊔ span ℂ (Set.range (fun j=>tensor (Y j) (Z j)))=⊤:=by
  let D:=fun j=>pool96 (m+2) (allowed96 y (slots j))
  have nz:∀j,(D j).Nonempty:=fun _=>⟨_,0,Submodule.zero_mem _,0,rfl⟩
  have free:∀j,∀i∈slots j,∀k:Fin (m+2),tensor (y i) (unit94 k)∈span ℂ (D j):=by
    intro j i hi k
    exact subset_span ⟨y i,subset_span ⟨i,hi,rfl⟩,_,rfl⟩
  obtain ⟨f,hf,hc⟩:=fill95 h slots cond D nz free
  change ∀j,∃u∈allowed96 y (slots j),∃v:Fin (m+2)→ℂ,f j=tensor u v at hf
  choose Y hY Z hZ using hf
  exact ⟨Y,Z,hY,by rw [←show f=(fun j=>tensor (Y j) (Z j)) from funext hZ];exact hc⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem eq84_96 [Fintype I] (hp:d+1≤P) (hq:e+1≤Q) (slots:J→Finset I)
    (cond:Cond95 P d Q e K m s z slots):
    ∃(a:Pack77 P d K (m+2) ℂ) (b:Pack77 Q e K (m+2) ℂ) (extra:Extra91 s z→Fin K→ℂ)
      (y:I→Fin K→ℂ) (Y:J→Fin K→ℂ) (Z:J→Fin (m+2)→ℂ),a.Proper ∧ b.Proper ∧
      (∀j,Y j∈allowed96 y (slots j)) ∧
      added91 a b extra ⊔ span ℂ (Set.range (fun j=>tensor (Y j) (Z j)))=⊤:=by
  obtain ⟨a,b,w,ha,hb,_,pr⟩:=eq83_93 hp hq K m s z
  obtain ⟨u,hu⟩:=(sweep95 pr I).point
  obtain ⟨Y,Z,hy,top⟩:=select96 hu slots cond
  exact ⟨a,b,w,Function.curry u,Y,Z,ha,hb,hy,top⟩

end
end
end RectangularH3.U2Jan
end

/- U2Receive99 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
section
variable {I:Type} [Fintype I] [DecidableEq I] {P h:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def space99 (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a) (Y:I→Fin K→ℂ) (Z:I→Fin l→ℂ)
    (W:I→Submodule ℂ (I→ℂ)):Submodule ℂ (Tx82 K l):=
  span ℂ ({x|∃t,x=tens (Y t) (Z t)} ∪
    {x|∃u,dst u=g ∧ ∃w∈W u,x=tens (jvec lc uo vsc Y u w) (Z u)})

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ordinary99 (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a) (Y:I→Fin K→ℂ) (Z:I→Fin l→ℂ)
    (W:I→Submodule ℂ (I→ℂ)) (i:I):
    tensor (Y i) (Z i)∈space99 lc uo vsc dst g Y Z W:=subset_span (Or.inl ⟨i,rfl⟩)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Matches99 (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a) (Y:I→Fin K→ℂ) (Z:I→Fin l→ℂ)
    (W:I→Submodule ℂ (I→ℂ)) (A:Pack77 P h K l ℂ) (e:Fin P↪I):Prop:=
  (∀i j,lc (e i)=lc (e j)) ∧ (∀i,uo (e i)=A.s i) ∧ (∀i,vsc (e i)=A.v i) ∧
  (∀i,Y (e i)=A.Y i) ∧ (∀i,Z (e i)=A.z i) ∧ (∀i,dst (e i)=g) ∧
  ∀w₀∈span ℂ (Set.range A.W),∀i,∃w∈W (e i),∀t,lc t=lc (e i)→w t=wext (le_refl P) e w₀ t

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Matches99.embedded {lc uo vsc:I→ℂ} {dst:I→Fin a} {g:Fin a} {Y:I→Fin K→ℂ} {Z:I→Fin l→ℂ}
    {W:I→Submodule ℂ (I→ℂ)} {A:Pack77 P h K l ℂ} {e:Fin P↪I}
    (ok:Matches99 lc uo vsc dst g Y Z W A e):
    A.space≤space99 lc uo vsc dst g Y Z W:=by
  obtain ⟨hl,hs,hv,hy,hz,hd,hw⟩:=ok
  have hh:=group_embed' (le_refl P) lc uo vsc dst Y Z W id (fun _=>g) g
    1 1 e e.injective A.s A.v 0 A.Y A.z (span ℂ (Set.range A.W)) hl hs hv
    (fun i=>by rw [Matrix.one_mulVec,hy]) (fun i=>by rw [Matrix.one_mulVec,hz])
    hd (fun i=>⟨e i,rfl,rfl⟩) hw
  apply hh.trans
  apply span_mono
  rintro _ (⟨t,_,rfl⟩|⟨u,hu,w,hw',rfl⟩)
  · exact .inl ⟨t,by simp⟩
  exact .inr ⟨u,hu,w,hw',by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem quotient99 (blk:I→Fin a) (nxt:Fin a→Fin a)
    (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a)
    (y:I→Fin b→ℂ) (z:I→Fin c→ℂ) (W:I→Submodule ℂ (I→ℂ))
    (P:Matrix (Fin K) (Fin b) ℂ) (Q:Matrix (Fin l) (Fin c) ℂ)
    (sur:Function.Surjective Q.mulVec)
    (ker:∀v,P.mulVec v=0→v∈span ℂ (y '' {t|blk t=g}))
    (kq:∀v,Q.mulVec v=0→v∈span ℂ (z '' {t|blk t=g ∨ nxt (blk t)=g}))
    (Y:I→Fin K→ℂ) (Z:I→Fin l→ℂ)
    (hy:∀t,P.mulVec (y t)=Y t) (hz:∀t,Q.mulVec (z t)=Z t)
    (all:space99 lc uo vsc dst g Y Z W=⊤):
    span ℂ (recvSet blk nxt lc uo vsc dst y z W (Prod.fst:I × Fin a→_) Prod.snd g)=⊤:=by
  apply recv_of_quot blk nxt lc uo vsc dst y z W Prod.fst Prod.snd g P Q sur ker kq
  rw [eq_top_iff,←all]
  apply span_mono
  rintro _ (⟨t,rfl⟩|⟨u,hg,w,hw,rfl⟩)
  · exact .inl ⟨(t,g),rfl,by rw [hy,hz]⟩
  exact .inr ⟨u,hg,w,hw,by rw [jvec98 lc uo vsc P y Y hy,hz]⟩

end
end
end RectangularH3.U2Jan
end

/- U2Split196 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def weights196 (blk:ι→Fin a) (tag:ι→Fin 3) (pt p q:κ→ι) (toG:κ→Fin a)
    (g:Fin a) (C:Matrix ι ι ℂ) (u:ι):Submodule ℂ (ι→ℂ):=
  span ℂ {w|∃k,pt k=u ∧ tag u≠2 ∧ toG k=g ∧ w=pair184 blk tag C (p k) (q k)}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem normal196 :
    space99 (level181 ∘ tag) uo vsc (out181 tag blk A B) g Y Z
      (weights196 blk tag pt p q toG g C) ≤ short191 blk tag A B uo vsc pt p q toG g Y Z C:=by
  apply span_le.mpr
  rintro _ (⟨t,rfl⟩|⟨u,dst,w,hw,rfl⟩)
  · exact subset_span (.inl ⟨t,rfl⟩)
  let L:=(tensL1 (Z u)).comp (jvecL (level181 ∘ tag) uo vsc Y u)
  let S:=short191 blk tag A B uo vsc pt p q toG g Y Z C
  have sm:weights196 blk tag pt p q toG g C u≤S.comap L:=by
    apply span_le.mpr
    rintro _ ⟨k,hu,hz,hg,rfl⟩
    apply Submodule.mem_comap.mpr
    apply subset_span
    refine .inr ⟨k,hg,?_⟩
    rw [hu,on174 _ _ _ _ _ _ _ _ _ (by simp [mark181,hz]),if_pos dst.symm]
    rfl
  exact sm hw

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem extra196 {D:ι→Fin K→ℂ} (k:κ)
    (hk:toG k=g) (mark:tag (pt k)=2) (active:g=A (blk (pt k)) ∨ g=B (blk (pt k)))
    (hp:tag (p k)=0) (hq:tag (q k)=1)
    (h:Sparse183 blk tag C) (nz:C.det≠0):
    tens (D (q k)-D (p k)) (Z (pt k)) ∈
      short191 blk tag A B uo vsc pt p q toG g (move183 C D) Z C:=by
  let w:=pair184 blk tag C (p k) (q k)
  have side:∀j,w j≠0→(level181 ∘ tag) j≠(level181 ∘ tag) (pt k):=by
    intro j e eq
    have t:tag j=2:=(inject181 eq).trans mark
    simp [w,pair184,mask183,t,hp,hq] at e
  obtain ⟨r,s⟩:=line184 blk tag C h D (p k) (q k) hp hq
  suffices f:C.det • tens (D (q k)-D (p k)) (Z (pt k))∈
      short191 blk tag A B uo vsc pt p q toG g (move183 C D) Z C by
    have t:=Submodule.smul_mem _ C.det⁻¹ f
    rwa [smul_smul,inv_mul_cancel₀ nz,one_smul] at t
  apply subset_span
  refine .inr ⟨k,hk,?_⟩
  rw [special174 _ _ _ _ _ _ _ _ _ side,special181 _ _ _ _ mark,s,r,←smul_sub]
  simp only [mark181,if_pos mark,if_pos active,one_smul]
  exact (map_smul (tensL1 (Z (pt k))) C.det (D (q k)-D (p k))).symm

end
end RectangularH3.U2Jan
end

/- U2Fit100 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}

section
variable {I J:Type} [Fintype I] [DecidableEq I]
  {P Q h h' s z m:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Fits100 (lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a)
    (Y:I→Fin K→ℂ) (Z:I→Fin (m+2)→ℂ) (W:I→Submodule ℂ (I→ℂ))
    (A:Pack77 P h K (m+2) ℂ) (B:Pack77 Q h' K (m+2) ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (R:J→Fin K→ℂ) (T:J→Fin (m+2)→ℂ) : Prop where
  first:∃e:Fin P↪I,Matches99 lc uo vsc dst g Y Z W A e
  second:∃e:Fin Q↪I,Matches99 lc uo vsc dst g Y Z W B e
  additional:∀k,newColumn91 m extra k ∈space99 lc uo vsc dst g Y Z W
  ordinary:∀j,∃t,Y t=R j ∧ Z t=T j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Fits100.top {lc uo vsc:I→ℂ} {dst:I→Fin a} {g:Fin a}
    {Y:I→Fin K→ℂ} {Z:I→Fin (m+2)→ℂ} {W:I→Submodule ℂ (I→ℂ)}
    {A:Pack77 P h K (m+2) ℂ} {B:Pack77 Q h' K (m+2) ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {R:J→Fin K→ℂ} {T:J→Fin (m+2)→ℂ}
    (fit:Fits100 lc uo vsc dst g Y Z W A B extra R T)
    (full:added91 A B extra ⊔ span ℂ (Set.range (fun j=>tensor (R j) (T j)))=⊤):
    space99 lc uo vsc dst g Y Z W=⊤:=by
  obtain ⟨⟨_,left⟩,⟨_,right⟩,add,ord⟩:=fit
  rw [eq_top_iff,←full]
  refine sup_le (sup_le (sup_le left.embedded right.embedded) (span_le.mpr ?_)) (span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact add i
  rintro _ ⟨j,rfl⟩
  obtain ⟨t,hy,hz⟩:=ord j
  change tensor (R j) (T j)∈space99 lc uo vsc dst g Y Z W
  rw [←hy,←hz]
  exact ordinary99 _ _ _ _ _ _ _ _ t

variable {U:Type} [Fintype U] [DecidableEq U] [Fintype J]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem transport100 (hp:h+1≤P) (hq:h'+1≤Q) (slots:J→Finset U)
    (cond:Cond95 P h Q h' K m s z slots)
    (goal:Prop)
    (assign:∀ (A:Pack77 P h K (m+2) ℂ) (B:Pack77 Q h' K (m+2) ℂ)
      (extra:Extra91 s z→Fin K→ℂ) (y:U→Fin K→ℂ)
      (R:J→Fin K→ℂ) (T:J→Fin (m+2)→ℂ),
      A.Proper→B.Proper→(∀j,R j∈allowed96 y (slots j))→
      (∃(lc uo vsc:I→ℂ) (dst:I→Fin a) (g:Fin a) (Y:I→Fin K→ℂ)
        (Z:I→Fin (m+2)→ℂ) (W:I→Submodule ℂ (I→ℂ)),
        Fits100 lc uo vsc dst g Y Z W A B extra R T ∧
        (space99 lc uo vsc dst g Y Z W=⊤→goal))):goal:=by
  obtain ⟨A,B,extra,y,R,T,ha,hb,hy,top⟩:=eq84_96 hp hq slots cond
  obtain ⟨_,_,_,_,_,_,_,_,fit,close⟩:=assign A B extra y R T ha hb hy
  exact close (fit.top top)

end

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Local100 (K l:ℕ) (nxt:Fin a→Fin a) (lc uo vsc:IBPt prv d f→ℂ)
    (dst:IBPt prv d f→Fin a) (g:Fin a):Prop:=
  ∃(C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ) (Z:IBPt prv d f→Fin l→ℂ),
    C g=1 ∧ (∀k:Lab prv d f g,D (tag57 (prv:=prv) g k)=0) ∧
    (∀t:IBPt prv d f,t.1=g ∨ nxt t.1=g→Z t=0) ∧
    space99 lc uo vsc dst g (draw98 C D) Z (W97 nxt C)=⊤

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem receiver100 (g:Fin a) (ne:prv g≠g) (dim:b=d g+d (prv g)+f g+K)
    (lc uo vsc:IBPt prv d f→ℂ) (dst:IBPt prv d f→Fin a)
    (dimZ:∀Z:IBPt prv d f→Fin l→ℂ,(∀t,t.1=g ∨ nxt t.1=g→Z t=0)→
      ∃(z:IBPt prv d f→Fin c→ℂ) (Q:Matrix (Fin l) (Fin c) ℂ),
      Function.Surjective Q.mulVec ∧
      (∀v,Q.mulVec v=0→v∈span ℂ (z '' {t:IBPt prv d f|t.1=g ∨ nxt t.1=g})) ∧
      ∀t,Q.mulVec (z t)=Z t)
    (localH:Local100 K l nxt lc uo vsc dst g):
    ∃(X:∀i,Fin (d i)→Fin b→ℂ) (F:∀i,Fin (f i)→Fin b→ℂ)
      (C:Mix97 prv d f) (z:IBPt prv d f→Fin c→ℂ),
      span ℂ (recvSet Sigma.fst nxt lc uo vsc dst (yC X F C) z (W97 nxt C)
        (Prod.fst:IBPt prv d f × Fin a→_) Prod.snd g)=⊤:=by
  obtain ⟨C,D,Z,unit,zero,dro,top⟩:=localH
  obtain ⟨X,F,P,ker,hy⟩:=lift98 g ne dim C D unit zero
  obtain ⟨z,Q,sur,kq,hz⟩:=dimZ Z dro
  exact ⟨X,F,C,z,quotient99 Sigma.fst nxt lc uo vsc dst g _ z (W97 nxt C) P Q sur ker kq _ _ hy hz top⟩
end
end RectangularH3.U2Jan
end

/- U2Rows102 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {I J:Type} [Fintype I] [Fintype J]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complement102 (e:J↪I) :
    ∃(n:ℕ) (φ:J ⊕ Fin n≃I),∀j,φ (.inl j)=e j:=by
  classical
  let p:I→Prop:=fun i=>i∈Set.range e
  let R:={i:I // ¬p i}
  let t:=Equiv.ofInjective e e.injective
  let φ:J ⊕ Fin (Fintype.card R)≃I:=
    (Equiv.sumCongr t (Fintype.equivFin R).symm).trans (Equiv.sumCompl p)
  exact ⟨_,φ,fun _=>rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem complete102 [DecidableEq I] (e:J↪I) (v:J→I→ℂ) (li:LinearIndependent ℂ v):
    ∃C:Matrix I I ℂ,C.det≠0 ∧ ∀j,C (e j)=v j:=by
  obtain ⟨n,φ,hφ⟩:=complement102 e
  let S:=span ℂ (Set.range v)
  have dim:finrank ℂ (⊤:Submodule ℂ (I→ℂ))=finrank ℂ S+n:=by
    rw [finrank_top,Module.finrank_pi,show S=span ℂ (Set.range v) from rfl,finrank_span_eq_card li,
      ←Fintype.card_congr φ,Fintype.card_sum,Fintype.card_fin]
  obtain ⟨u,_,hu⟩:=extend_li S ⊤ le_top n dim
  have hu':=li_sum_of_quot S v (fun j=>subset_span ⟨j,rfl⟩) li u hu
  let C:Matrix I I ℂ:=Matrix.of (Sum.elim v u ∘ φ.symm)
  have cli:LinearIndependent ℂ (fun i=>C i):=hu'.comp φ.symm φ.symm.injective
  refine ⟨C,?_,fun j=>?_⟩
  · intro zero
    obtain ⟨w,hw,he⟩:=Matrix.exists_vecMul_eq_zero_iff.mpr zero
    apply hw
    rw [Matrix.vecMul_eq_sum] at he
    funext i
    exact Fintype.linearIndependent_iff.mp cli w he i
  rw [←hφ]
  funext i
  simp [C]

/- Embed P-tuples as rows supported on a chosen set of basis positions. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def put102 [DecidableEq I] (e:J↪I):(J→ℂ)→ₗ[ℂ](I→ℂ) where
  toFun v i:=∑j,if e j=i then v j else 0
  map_add' v w:=by
    funext i
    simp only [Pi.add_apply,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;>simp
  map_smul' c v:=by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;>simp

omit [Fintype I] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem read102 [DecidableEq I] (e:J↪I) (v:J→ℂ) (j:J):put102 e v (e j)=v j:=by
  change (∑i,if e i = e j then v i else 0) = v j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi;exact if_neg (fun a=>hi (e.injective a))
  simp

omit [Fintype I] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem inj102 [DecidableEq I] (e:J↪I):Function.Injective (put102 e):=by
  intro u v eq
  funext i
  rw [←read102 e u i,eq,read102]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pair102 [DecidableEq I] (e:J↪I) (v:J→ℂ) (w:I→ℂ):
    (∑i,put102 e v i*w i)=∑j,v j*w (e j):=by
  simp only [put102,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pairV102 [DecidableEq I] (e:J↪I) (v:J→ℂ) (w:I→Fin K→ℂ):
    (∑i,put102 e v i • w i)=∑j,v j • w (e j):=by
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact pair102 e v (fun i=>w i k)

end
end RectangularH3.U2Jan
end

/- U2Assign103 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P h:ℕ} {I:Type} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def putRows103 (q:Fin P↪I) (R:Matrix (Fin P) (Fin P) ℂ) (i:Fin P) :=
  put102 q (R i)

omit [Fintype I] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem decode103 (q:Fin P↪I) (A B:Matrix (Fin P) (Fin P) ℂ)
    (hab:A*B=1) (j:Fin P) (k:I):
    (∑i,A j i * putRows103 q B i k)=if q j=k then 1 else 0:=by
  let v:=fun t=>if q t=k then (1:ℂ) else 0
  have eq (i):putRows103 q B i k=(B *ᵥ v) i:=by
    simp [putRows103,put102,Matrix.mulVec,dotProduct,v]
  simp_rw [eq]
  change (A *ᵥ B *ᵥ v) j=v j
  rw [Matrix.mulVec_mulVec,hab,Matrix.one_mulVec]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem draw103 (q:Fin P↪I) (A B:Matrix (Fin P) (Fin P) ℂ)
    (hab:B*A=1) (Y:Fin P→Fin K→ℂ) (D:I→Fin K→ℂ)
    (eq:∀j,D (q j)=∑i,A j i • Y i) (i:Fin P):
    (∑k,putRows103 q B i k • D k)=Y i:=by
  unfold putRows103
  rw [pairV102]
  funext b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq]
  let v:=fun j=>Y j b
  change (B *ᵥ A *ᵥ v) i=v i
  rw [Matrix.mulVec_mulVec,hab,Matrix.one_mulVec]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Ready103 (q:Fin P↪I) (p:Fin h↪Fin P) (W:Fin h→Fin P→ℂ)
    (Y:Fin P→Fin K→ℂ) (T:Fin P→I→ℂ) (D:Fin P→Fin K→ℂ):Prop:=
  LinearIndependent ℂ T ∧
  (∀j k,(∑i,W j i * T i k)=if q (p j)=k then 1 else 0) ∧
  (∀D':I→Fin K→ℂ,(∀j,D' (q j)=D j)→∀i,(∑k,T i k • D' k)=Y i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem assign103 (q:Fin P↪I) (p:Fin h↪Fin P) (W:Fin h→Fin P→ℂ)
    (Y:Fin P→Fin K→ℂ) (hw:LinearIndependent ℂ W):
    ∃T D,Ready103 q p W Y T D:=by
  obtain ⟨A,ha,row⟩:=complete102 p W hw
  have h1:=Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)
  have h2:=Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha)
  have li:=Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_ne_zero_of_left_inverse h1)
  refine ⟨putRows103 q A⁻¹,fun j=>∑i,A j i • Y i,?_,?_,?_⟩
  · exact li.map' (put102 q) (LinearMap.ker_eq_bot.mpr (inj102 q))
  · intro j k
    rw [←row j]
    exact decode103 q A A⁻¹ h1 _ _
  exact fun D eq=>draw103 q A A⁻¹ h2 Y D eq

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem adj103 (C:Matrix I I ℂ) (w:I→ℂ) (j:I)
    (h:∀k,(∑i,w i*C i k)=if j=k then 1 else 0) (k:I):
    C.det*w k=C.adjugate j k:=by
  have h':w ᵥ* C=Pi.single j 1:=by
    funext t
    rw [Matrix.vecMul,dotProduct,h]
    simp [Pi.single_apply,eq_comm]
  have ht:=congrArg (fun v=>v ᵥ* C.adjugate) h'
  change (w ᵥ* C) ᵥ* C.adjugate=(Pi.single j 1: I→ℂ) ᵥ* C.adjugate at ht
  rw [Matrix.vecMul_vecMul,Matrix.mul_adjugate,Matrix.vecMul_smul,Matrix.vecMul_one,
      Matrix.single_vecMul,one_smul] at ht
  exact congrFun ht k

end
end RectangularH3.U2Jan
end

/- U2Split197 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {P h:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem mask197 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ) (e:Fin P↪ι)
    (w:Fin P→ℂ) (r:ι) (ok:∀i,blk (e i)=blk r ∧ tag (e i)=tag r)
    (row:∀t,(∑i,w i*C (e i) t)=if r=t then 1 else 0) (t:ι):
    mask183 blk tag C r t=C.det * put102 e w t:=by
  have test:∀j,(∑i,put102 e w i*C i j)=if r=j then 1 else 0:=by
    intro j
    rw [pair102 e w (fun i=>C i j),row]
  rw [mask183]
  split
  · exact (adj103 C _ r test t).symm
  next f=>
    have off:put102 e w t=0:=by
      change (∑i,if e i=t then w i else 0)=0
      apply sum_eq_zero
      intro i _
      apply if_neg
      rintro rfl
      exact f (ok i)
    rw [off,mul_zero]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem draw197 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (u:ι) (k:κ)
    (e:Fin P↪ι) (w:Fin P→ℂ) (r:ι)
    (nz:C.det≠0) (pos:pt k=u) (reg:tag u≠2) (dest:toG k=g)
    (ok:∀i,blk (e i)=blk r ∧ tag (e i)=tag r)
    (side:(p k=r ∧ tag (q k)≠tag u) ∨ (q k=r ∧ tag (p k)≠tag u))
    (row:∀t,(∑i,w i*C (e i) t)=if r=t then 1 else 0):
    ∃v∈weights196 blk tag pt p q toG g C u,∀t,tag t=tag u→v t=put102 e w t:=by
  refine ⟨C.det⁻¹ • pair184 blk tag C (p k) (q k),
    Submodule.smul_mem _ _ (subset_span ⟨k,pos,reg,dest,rfl⟩),fun t ht=>?_⟩
  have hr:=mask197 blk tag C e w r ok row t
  simp only [Pi.smul_apply,smul_eq_mul,pair184]
  rcases side with ⟨ep,hn⟩|⟨eq,hn⟩
  · have off:mask183 blk tag C (q k) t=0:=by simp [mask183,ht,Ne.symm hn]
    rw [off,ep,add_zero,hr,inv_mul_cancel_left₀ nz]
  have off:mask183 blk tag C (p k) t=0:=by simp [mask183,ht,Ne.symm hn]
  rw [off,eq,zero_add,hr,inv_mul_cancel_left₀ nz]

end
end RectangularH3.U2Jan
end

/- U2Split198 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {P h:ℕ}

omit [Fintype ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem extend198 (e:Fin P↪ι) (V:Submodule ℂ (ι→ℂ)) (W:Fin h→Fin P→ℂ)
    (tag:ι→Fin 3) (u:ι)
    (hit:∀j,∃v∈V,∀t,tag t=tag u→v t=put102 e (W j) t)
    (w:Fin P→ℂ) (hw:w∈span ℂ (Set.range W)):
    ∃v∈V,∀t,(level181 ∘ tag) t=(level181 ∘ tag) u→v t=wext (le_refl P) e w t:=by
  suffices ht:∃v∈V,∀t,tag t=tag u→v t=put102 e w t by
    obtain ⟨v,hv,g⟩:=ht
    exact ⟨v,hv,fun t he=>g t (inject181 he)⟩
  induction hw using Submodule.span_induction with
  | mem w h=>obtain ⟨j,rfl⟩:=h;exact hit j
  | zero=>exact ⟨0,zero_mem _,fun t _=>by simp⟩
  | add x y _ _ ex ey=>
    obtain ⟨v,hv,f⟩:=ex
    obtain ⟨v',hv',f'⟩:=ey
    exact ⟨v+v',add_mem hv hv',fun t ht=>by rw [Pi.add_apply,map_add,Pi.add_apply,f t ht,f' t ht]⟩
  | smul a x _ ex=>
    obtain ⟨v,hv,f⟩:=ex
    exact ⟨a • v,Submodule.smul_mem _ a hv,fun t ht=>by rw [Pi.smul_apply,map_smul,Pi.smul_apply,f t ht]⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Active198 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a) (uo vsc:ι→ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (Y:ι→Fin K→ℂ) (Z:ι→Fin l→ℂ) (C:Matrix ι ι ℂ)
    (U:Pack77 P h K l ℂ) (e:Fin P↪ι) (r:Fin h→ι):Prop where
  mono:∀i j,tag (e i)=tag (e j)
  norm:∀i,tag (e i)≠2
  send:∀i,out181 tag blk A B (e i)=g
  slopes:∀i,uo (e i)=U.s i
  speeds:∀i,vsc (e i)=U.v i
  first:∀i,Y (e i)=U.Y i
  last:∀i,Z (e i)=U.z i
  ref:∀j i,blk (e i)=blk (r j) ∧ tag (e i)=tag (r j)
  row:∀j t,(∑i,U.W j i*C (e i) t)=if r j=t then 1 else 0
  chosen:∀j i,∃k,pt k=e i ∧ toG k=g ∧
    ((p k=r j ∧ tag (q k)≠tag (e i)) ∨ (q k=r j ∧ tag (p k)≠tag (e i)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Active198.embed {U:Pack77 P h K l ℂ} {e:Fin P↪ι} {r:Fin h→ι}
    (z:Active198 blk tag A B uo vsc pt p q toG g Y Z C U e r) (nz:C.det≠0):
    U.space ≤ short191 blk tag A B uo vsc pt p q toG g Y Z C:=by
  apply le_trans _ normal196
  apply Matches99.embedded (e:=e)
  refine ⟨fun i j=>congrArg level181 (z.mono i j),z.slopes,z.speeds,z.first,z.last,z.send,?_⟩
  intro w hw i
  apply extend198 e _ U.W tag (e i) _ w hw
  intro j
  obtain ⟨k,pos,dest,side⟩:=z.chosen j i
  exact draw197 blk tag C pt p q toG g _ k e (U.W j) (r j) nz pos (z.norm i) dest (z.ref j) side (z.row j)

end
end RectangularH3.U2Jan
end

/- U2Split199 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {J:Type} {Z':ι→Fin (m+2)→ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Arg199 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (D:ι→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (i:Extra91 s z):Prop:=
  (∃u,move183 C D u=extra i ∧ Z u=Pi.single (dir91 m i) 1) ∨
  (∃k,toG k=g ∧ tag (pt k)=2 ∧ (g=A (blk (pt k)) ∨ g=B (blk (pt k))) ∧
    tag (p k)=0 ∧ tag (q k)=1 ∧ D (q k)-D (p k)=extra i ∧ Z (pt k)=Pi.single (dir91 m i) 1)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem add199 {D:ι→Fin K→ℂ} {extra:Extra91 s z→Fin K→ℂ} {i:Extra91 s z}
    (h:Sparse183 blk tag C) (nz:C.det≠0)
    (v:Arg199 blk tag A B pt p q toG g D Z' C extra i):
    newColumn91 m extra i ∈ short191 blk tag A B uo vsc pt p q toG g (move183 C D) Z' C:=by
  change tens (extra i) (Pi.single (dir91 m i) 1) ∈ _
  rcases v with ⟨u,h1,h2⟩|⟨k,dest,mark,act,hp,hq,h1,h2⟩
  · rw [←h1,←h2]
    exact subset_span (.inl ⟨u,rfl⟩)
  rw [←h1,←h2]
  exact extra196 k dest mark act hp hq h nz

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Fits199 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a) (uo vsc:ι→ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (D:ι→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ)
    (U:Pack77 P h K (m+2) ℂ) (V:Pack77 Q h' K (m+2) ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (R:J→Fin K→ℂ) (T:J→Fin (m+2)→ℂ):Prop where
  one:∃e r,Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C U e r
  two:∃e r,Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C V e r
  stars:∀i,Arg199 blk tag A B pt p q toG g D Z C extra i
  ordinary:∀j,∃t,move183 C D t=R j ∧ Z t=T j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Fits199.full {D:ι→Fin K→ℂ} {U:Pack77 P h K (m+2) ℂ} {V:Pack77 Q h' K (m+2) ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {R:J→Fin K→ℂ} {T:J→Fin (m+2)→ℂ}
    (fit:Fits199 blk tag A B uo vsc pt p q toG g D Z' C U V extra R T)
    (sp:Sparse183 blk tag C) (nz:C.det≠0)
    (top:added91 U V extra ⊔ span ℂ (Set.range (fun j=>tensor (R j) (T j)))=⊤):
    short191 blk tag A B uo vsc pt p q toG g (move183 C D) Z' C=⊤:=by
  obtain ⟨⟨_,_,left⟩,⟨_,_,right⟩,stars,ord⟩:=fit
  rw [eq_top_iff,←top]
  refine sup_le (sup_le (sup_le (left.embed nz) (right.embed nz)) (span_le.mpr ?_)) (span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact add199 sp nz (stars i)
  rintro _ ⟨j,rfl⟩
  obtain ⟨t,hy,hz⟩:=ord j
  change tens (R j) (T j)∈_
  rw [←hy,←hz]
  exact subset_span (.inl ⟨t,rfl⟩)

end
end RectangularH3.U2Jan
end

/- U2Active104 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {P:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def seat104 (i:Fin a) (e:Fin P↪Lab prv d f i):Fin P↪IBPt prv d f:=
  ⟨fun j=>⟨i,e j⟩,fun _ _ he=>e.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem at104 (i:Fin a) (e:Fin P↪Lab prv d f i) (v:Fin P→ℂ) (t:Lab prv d f i):
    put102 (seat104 i e) v ⟨i,t⟩=put102 e v t:=by
  change (∑j,if (⟨i,e j⟩:IBPt prv d f)=⟨i,t⟩ then v j else 0)=(∑j,if e j=t then v j else 0)
  simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem outside104 (i:Fin a) (e:Fin P↪Lab prv d f i) (v:Fin P→ℂ)
    (t:IBPt prv d f) (h:t.1≠i):put102 (seat104 i e) v t=0:=by
  change (∑j,if seat104 i e j=t then v j else 0)=0
  exact Finset.sum_eq_zero (fun j _=>if_neg (fun z=>h (congrArg Sigma.fst z.symm)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem raw104 (i:Fin a) (e:Fin P↪Lab prv d f i) (nxt:Fin a→Fin a) (C:Mix97 prv d f)
    (w:Fin P→ℂ) (j:Fin (d i)) (v:Lab prv d f i)
    (hc:(C i).det≠0) (hn:(C (nxt i)).det≠0)
    (row:∀k,(∑t,w t * C i (e t) k)=if Sum.inl j=k then 1 else 0):
    put102 (seat104 i e) w∈W97 nxt C ⟨i,v⟩:=by
  have req:∀k,(∑t,put102 e w t * C i t k)=if Sum.inl j=k then 1 else 0:=by
    intro k
    rw [pair102 e w (fun t=>C i t k)]
    exact row k
  have eq:coeff97 nxt C ⟨i,v⟩ j =
      ((C (nxt i)).det*(C i).det) • (put102 (seat104 i e) w):=by
    funext t
    by_cases h:t.1=i
    · obtain ⟨k,t⟩:=t
      change k=i at h
      subst k
      simp [coeff97,at104,←adj103 (C i) (put102 e w) (.inl j) req,mul_assoc]
    simp [coeff97,h,outside104 i e w t h]
  have mem:coeff97 nxt C ⟨i,v⟩ j∈W97 nxt C ⟨i,v⟩:=subset_span ⟨j,rfl⟩
  rw [eq] at mem
  have step:=Submodule.smul_mem _ ((C (nxt i)).det*(C i).det)⁻¹ mem
  rw [inv_smul_smul₀ (mul_ne_zero hn hc)] at step
  exact step

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem active104 (i:Fin a) (e q:Fin P↪Lab prv d f i) (p:Fin (d i)↪Fin P)
    (pos:∀j,q (p j)=.inl j)
    (nxt:Fin a→Fin a) (C:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ)
    (A:Pack77 P (d i) K l ℂ) (T:Fin P→Lab prv d f i→ℂ) (V:Fin P→Fin K→ℂ)
    (plan:Ready103 q p A.W A.Y T V)
    (hc:(C i).det≠0) (hn:(C (nxt i)).det≠0) (ct:∀r,C i (e r)=T r)
    (dv:∀j,D (tag57 (prv:=prv) i (q j))=V j):
    (∀j,draw98 C D (seat104 i e j)=A.Y j) ∧
    (∀w∈span ℂ (Set.range A.W),∀k,wext (le_refl P) (seat104 i e) w∈W97 nxt C (seat104 i e k)):=by
  constructor
  · intro j
    change (∑k,C i (e j) k • D (tag57 (prv:=prv) i k))=_
    rw [ct]
    exact plan.2.2 _ dv _
  intro w hw k
  suffices hm:span ℂ (Set.range A.W) ≤ (W97 nxt C (seat104 i e k)).comap
      (put102 (seat104 i e)) from hm hw
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply raw104 i e nxt C (A.W j) j (e k) hc hn
  intro t
  simp_rw [ct]
  rw [plan.2.1,pos]

end
end RectangularH3.U2Jan
end

/- U2Regular105 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
open MvPolynomial
variable {J:Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pencil105 (A B:Mix97 prv d f) (i:Fin a):
    Matrix (Lab prv d f i) (Lab prv d f i) (MvPolynomial Unit ℂ):=
  Matrix.of fun j k=>MvPolynomial.C (A i j k)+MvPolynomial.X ()*
    MvPolynomial.C (B i j k-A i j k)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def value105 (A B:Mix97 prv d f) (u:Unit→ℂ):Mix97 prv d f:=
  fun i=>(pencil105 A B i).map (MvPolynomial.eval u)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem formula105 (A B:Mix97 prv d f) (u:Unit→ℂ) (i:Fin a) (j k:Lab prv d f i):
    value105 A B u i j k=A i j k+u ()*(B i j k-A i j k):=by
  simp [value105,pencil105]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem start105 (A B:Mix97 prv d f) :value105 A B 0=A:=by
  funext i
  ext j k
  simp [formula105]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem end105 (A B:Mix97 prv d f) :value105 A B 1=B:=by
  funext i
  ext j k
  rw [formula105,Pi.one_apply,one_mul,add_sub_cancel]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fixed105 (A B:Mix97 prv d f) (u:Unit→ℂ) (i:Fin a) (j:Lab prv d f i) (h:A i j=B i j):
    value105 A B u i j=A i j:=by
  funext k
  rw [formula105,h,sub_self,mul_zero,add_zero]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem safe105 (A B:Mix97 prv d f) (hb:∀i,(B i).det≠0):
    Dense78 fun u:Unit→ℂ=>∀i,(value105 A B u i).det≠0:=by
  refine Dense78.family (r:=fun i u=>(value105 A B u i).det≠0) (fun i=>?_)
  have eq (u:Unit→ℂ) : MvPolynomial.eval u (pencil105 A B i).det=(value105 A B u i).det:=
    (det_map_eval _ _).symm
  exact (Dense78.nz (pencil105 A B i).det 1 (by rw [eq,end105];exact hb i)).imp
    fun u h=>by rwa [←eq]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ord105 (D:ID57 d f→Fin K→ℂ) (ord:J→IBPt prv d f) (T:J→Fin l→ℂ)
    (A:Mix97 prv d f):=span ℂ (Set.range (fun j=>tensor (draw98 A D (ord j)) (T j)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rank105 [Fintype J] (A B:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ)
    (ord:J→IBPt prv d f) (T:J→Fin l→ℂ) (S:Submodule ℂ (Tx82 K l))
    (top:S ⊔ ord105 D ord T A=⊤):
    Dense78 fun u:Unit→ℂ=>S ⊔ ord105 D ord T (value105 A B u)=⊤:=by
  let g:J→Fin K→Fin l→MvPolynomial Unit ℂ:=fun j h k=>
    (∑t:Lab prv d f (ord j).1,pencil105 A B (ord j).1 (ord j).2 t *
      MvPolynomial.C (D (tag57 (prv:=prv) (ord j).1 t) h))*MvPolynomial.C (T j k)
  have eq (u:Unit→ℂ):
      span ℂ (Set.range fun j h k=>MvPolynomial.eval u (g j h k))=
      ord105 D ord T (value105 A B u):=by
    unfold ord105
    apply congrArg (span ℂ)
    apply congrArg Set.range
    funext j h k
    simp only [g,map_mul,map_sum,eval_C,tensor,draw98,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,value105,Matrix.map_apply]
  have low:finrank ℂ (Tx82 K l)≤finrank ℂ ↥(S ⊔
      span ℂ (Set.range fun j h k=>MvPolynomial.eval (0:Unit→ℂ) (g j h k))):=by
    rw [eq,start105,top,finrank_top]
  refine (extra92 S g 0 low).imp ?_
  intro u hu
  rw [eq] at hu
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hu)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem regular105 [Fintype J] (A B:Mix97 prv d f) (D:ID57 d f→Fin K→ℂ)
    (ord:J→IBPt prv d f) (T:J→Fin l→ℂ) (S:Submodule ℂ (Tx82 K l))
    (top:S ⊔ ord105 D ord T A=⊤) (hb:∀i,(B i).det≠0):
    ∃C:Mix97 prv d f,(∀i,(C i).det≠0) ∧ S ⊔ ord105 D ord T C=⊤ ∧
      ∀i j,A i j=B i j→C i j=A i j:=by
  obtain ⟨u,hu,ok⟩:=((safe105 A B hb).both (rank105 A B D ord T S top)).point
  exact ⟨_,hu,ok,fixed105 A B u⟩

end
end RectangularH3.U2Jan
end

/- U2Split200 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {J:Type}
open MvPolynomial

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pen200 (R S:Matrix ι ι ℂ):Matrix ι ι (MvPolynomial Unit ℂ):=
  Matrix.of fun j k=>MvPolynomial.C (R j k)+X ()*MvPolynomial.C (S j k-R j k)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def value200 (R S:Matrix ι ι ℂ) (u:Unit→ℂ):Matrix ι ι ℂ:=
  (pen200 R S).map (eval u)

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem formula200 (R S:Matrix ι ι ℂ) (u:Unit→ℂ) (j k:ι):
    value200 R S u j k=R j k+u ()*(S j k-R j k):=by
  simp [value200,pen200]

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem start200 (R S:Matrix ι ι ℂ):value200 R S 0=R:=by
  ext j k
  simp [formula200]

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem end200 (R S:Matrix ι ι ℂ):value200 R S 1=S:=by
  ext j k
  simp [formula200]

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sparse200 {R S:Matrix ι ι ℂ} (hr:Sparse183 blk tag R) (hs:Sparse183 blk tag S)
    (u:Unit→ℂ):Sparse183 blk tag (value200 R S u):=by
  intro i j h
  by_contra bad
  have r:R i j=0:=not_not.mp fun v=>bad (hr i j v)
  have s:S i j=0:=not_not.mp fun v=>bad (hs i j v)
  simp [formula200,r,s] at h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ord200 (D:ι→Fin K→ℂ) (ord:J→ι) (T:J→Fin l→ℂ) (R:Matrix ι ι ℂ):=
  span ℂ (Set.range (fun j=>tensor (move183 R D (ord j)) (T j)))

omit [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rank200 [Fintype J] (R S:Matrix ι ι ℂ) (D:ι→Fin K→ℂ)
    (ord:J→ι) (T:J→Fin l→ℂ) (L:Submodule ℂ (Tx82 K l))
    (top:L ⊔ ord200 D ord T R=⊤):Dense78 fun u=>L ⊔ ord200 D ord T (value200 R S u)=⊤:=by
  let f:J→Fin K→Fin l→MvPolynomial Unit ℂ:=fun j h k=>
    (∑t,pen200 R S (ord j) t * MvPolynomial.C (D t h))*MvPolynomial.C (T j k)
  have eq (u:Unit→ℂ):
      span ℂ (Set.range fun j h k=>MvPolynomial.eval u (f j h k))=ord200 D ord T (value200 R S u):=by
    unfold ord200
    apply congrArg (span ℂ)
    apply congrArg Set.range
    funext j h k
    simp only [f,map_mul,map_sum,eval_C,tensor,move183,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,value200,Matrix.map_apply]
  have low:finrank ℂ (Tx82 K l)≤finrank ℂ ↥(L ⊔
      span ℂ (Set.range fun j h k=>MvPolynomial.eval (0:Unit→ℂ) (f j h k))):=by
    rw [eq,start200,top,finrank_top]
  refine (extra92 L f 0 low).imp ?_
  intro u hu
  rw [eq] at hu
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hu)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem regular200 [Fintype J] {R S:Matrix ι ι ℂ} (hr:Sparse183 blk tag R) (hs:Sparse183 blk tag S)
    (nz:S.det≠0) (D:ι→Fin K→ℂ) (ord:J→ι) (T:J→Fin l→ℂ) (L:Submodule ℂ (Tx82 K l))
    (top:L ⊔ ord200 D ord T R=⊤):
    ∃C:Matrix ι ι ℂ,Sparse183 blk tag C ∧ C.det≠0 ∧ L ⊔ ord200 D ord T C=⊤ ∧
      ∀i,R i=S i→C i=R i:=by
  have eq (u:Unit→ℂ) : MvPolynomial.eval u (pen200 R S).det=(value200 R S u).det:=
    (det_map_eval _ _).symm
  have safe:Dense78 fun u=>(value200 R S u).det≠0:=
    (Dense78.nz (pen200 R S).det 1 (by rw [eq,end200];exact nz)).imp fun u h=>by rwa [←eq]
  obtain ⟨u,hu,ok⟩:=(safe.both (rank200 R S D ord T L top)).point
  refine ⟨_,sparse200 hr hs u,hu,ok,fun i hi=>?_⟩
  funext j
  rw [formula200,hi,sub_self,mul_zero,add_zero]

end
end RectangularH3.U2Jan
end

/- U2Place106 -/
section
open RectangularH3 RectangularH3.DuetU2 Submodule Matrix Module
namespace RectangularH3.U2Jan
noncomputable section
variable {a b c r K l:ℕ} {prv nxt:Fin a→Fin a} {d f:Fin a→ℕ}
variable {I J:Type} {P Q:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem patch106 {V:I→Type} (e:J↪I) (w:∀j,V (e j)) (fallback:∀i,V i):
    ∃u:∀i,V i,(∀j,u (e j)=w j) ∧ ∀i,(∀j,e j≠i)→u i=fallback i:=by
  classical
  let u (i:I):V i:=if h:∃j,e j=i then (Classical.choose_spec h) ▸ w (Classical.choose h)
    else fallback i
  refine ⟨u,fun j=>?_,fun i h=>?_⟩
  · have hm:∃k,e k=e j:=⟨j,rfl⟩
    unfold u
    rw [dif_pos hm]
    have aux:∀k (h:e k=e j),(h ▸ w k:V (e j))=w j:=by
      intro k hk
      have e1:=e.injective hk
      subst k
      rfl
    exact aux _ (Classical.choose_spec hm)
  unfold u
  exact dif_neg (not_exists.mpr h)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem replace106 (C:Mix97 prv d f) (ord:J↪IBPt prv d f)
    (w:∀j,Lab prv d f (ord j).1→ℂ):
    ∃A:Mix97 prv d f,(∀j,A (ord j).1 (ord j).2=w j) ∧
      ∀t:IBPt prv d f,(∀j,ord j≠t)→A t.1 t.2=C t.1 t.2:=by
  obtain ⟨u,hu,keep⟩:=patch106 (V:=fun t:IBPt prv d f=>Lab prv d f t.1→ℂ) ord w
    (fun t=>C t.1 t.2)
  exact ⟨fun i=>Matrix.of fun k=>u ⟨i,k⟩,hu,keep⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ready106 (g i j:Fin a) (ig:i≠g) (jg:j≠g) (ij:i≠j)
    (e:Fin P↪Lab prv d f i) (e':Fin Q↪Lab prv d f j)
    (T:Fin P→Lab prv d f i→ℂ) (T':Fin Q→Lab prv d f j→ℂ)
    (h:LinearIndependent ℂ T) (h':LinearIndependent ℂ T'):
    ∃B:Mix97 prv d f,(∀k,(B k).det≠0) ∧ B g=1 ∧ (∀r,B i (e r)=T r) ∧ (∀r,B j (e' r)=T' r):=by
  obtain ⟨A,ha,ta⟩:=complete102 e T h
  obtain ⟨A',ha',ta'⟩:=complete102 e' T' h'
  let U:Mix97 prv d f:=fun _=>1
  let B:Mix97 prv d f:=Function.update (Function.update U i A) j A'
  have bi:B i=A:=by simp [B,ij]
  have bj:B j=A':=by simp [B]
  have bg:B g=1:=by simp [B,Ne.symm ig,Ne.symm jg,U]
  refine ⟨B,fun k=>?_,bg,by rw [bi];exact ta,by rw [bj];exact ta'⟩
  by_cases hi:k=i
  · subst k;rw [bi];exact ha
  by_cases hj:k=j
  · subst k;rw [bj];exact ha'
  simp [B,hi,hj,U]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rows106 (D:ID57 d f→Fin K→ℂ) (ord:J→IBPt prv d f)
    (R:J→Fin K→ℂ)
    (h:∀j,R j∈span ℂ (Set.range (fun k:Lab prv d f (ord j).1=>D (tag57 (prv:=prv) (ord j).1 k)))):
    ∃w:∀j,Lab prv d f (ord j).1→ℂ,∀j,∑k,w j k • D (tag57 (prv:=prv) (ord j).1 k)=R j:=by
  have chooseR:=fun j=>(Submodule.mem_span_range_iff_exists_fun ℂ).mp (h j)
  choose w hw using chooseR
  exact ⟨w,hw⟩
end
end RectangularH3.U2Jan
end

/- U2Split201 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {I J:Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def avail201 (blk:ι→Fin a) (tag:ι→Fin 3) (D:ι→Fin K→ℂ) (t:ι):=
  span ℂ (D '' {j|blk t=blk j ∧ tag t=tag j})

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem realize201 (blk:ι→Fin a) (tag:ι→Fin 3) (D:ι→Fin K→ℂ) (t:ι) (v:Fin K→ℂ)
    (e:v∈avail201 blk tag D t):
    ∃w:ι→ℂ,(∀i,w i≠0→blk t=blk i ∧ tag t=tag i) ∧ (∑i,w i • D i)=v:=by
  unfold avail201 at e
  induction e using Submodule.span_induction with
  | mem v h=>
    obtain ⟨i,hi,rfl⟩:=h
    refine ⟨Pi.single i 1,fun j hj=>?_,by simp [Pi.single_apply,ite_smul]⟩
    by_cases he:j=i
    · rwa [he]
    simp [he] at hj
  | zero=>exact ⟨0,fun _ h=>(h rfl).elim,by simp⟩
  | add x y _ _ hx hy=>
    obtain ⟨u,h1,h2⟩:=hx
    obtain ⟨v,h3,h4⟩:=hy
    refine ⟨u+v,fun i h=>?_,by simp only [Pi.add_apply,add_smul,sum_add_distrib,h2,h4]⟩
    by_cases e:u i=0
    · exact h3 i (by simpa [e] using h)
    exact h1 i e
  | smul r x _ hx=>
    obtain ⟨u,h1,h2⟩:=hx
    refine ⟨r • u,fun i h=>h1 i (fun e=>h (by simp [e])),?_⟩
    rw [←h2,Finset.smul_sum]
    simp only [Pi.smul_apply,smul_smul,smul_eq_mul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem alter201 [Fintype J] (S:Matrix ι ι ℂ) (hs:Sparse183 blk tag S) (nz:S.det≠0)
    (D:ι→Fin K→ℂ) (ord:J↪ι) (R:J→Fin K→ℂ) (T:J→Fin l→ℂ)
    (L:Submodule ℂ (Tx82 K l)) (ok:∀j,R j∈avail201 blk tag D (ord j))
    (top:L ⊔ span ℂ (Set.range (fun j=>tensor (R j) (T j)))=⊤):
    ∃C:Matrix ι ι ℂ,Sparse183 blk tag C ∧ C.det≠0 ∧ L ⊔ ord200 D ord T C=⊤ ∧
      ∀i,(∀j,ord j≠i)→C i=S i:=by
  choose w good ev using fun j=>realize201 blk tag D (ord j) (R j) (ok j)
  obtain ⟨u,hit,keep⟩:=patch106 (V:=fun _=>ι→ℂ) ord w S
  let M:Matrix ι ι ℂ:=Matrix.of u
  have hm:Sparse183 blk tag M:=by
    intro i
    by_cases e:∃j,ord j=i
    · obtain ⟨j,rfl⟩:=e
      change ∀k,u (ord j) k≠0→_
      rw [hit]
      exact good j
    change ∀k,u i k≠0→_
    rw [keep _ (not_exists.mp e)]
    exact hs i
  have o:∀j,move183 M D (ord j)=R j:=by
    intro j
    change (∑i,u (ord j) i • D i)=_
    rw [hit,ev]
  have init:L ⊔ ord200 D ord T M=⊤:=by simpa only [ord200,o] using top
  obtain ⟨C,hc,n,h,fix⟩:=regular200 hm hs nz D ord T L init
  exact ⟨C,hc,n,h,fun i he=>(fix i (keep i he)).trans (keep i he)⟩

end
end RectangularH3.U2Jan
end

/- U2Split202 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Active198.change {U:Pack77 P h K l ℂ} {e:Fin P↪ι} {r:Fin h→ι}
    {D:ι→Fin K→ℂ} {C':Matrix ι ι ℂ} {Z₁:ι→Fin l→ℂ}
    (h:Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C U e r)
    (eq:∀i,C' (e i)=C (e i)) (eq':∀i,Z₁ (e i)=Z (e i)):
    Active198 blk tag A B uo vsc pt p q toG g (move183 C' D) Z₁ C' U e r:=by
  refine ⟨h.mono,h.norm,h.send,h.slopes,h.speeds,fun i=>?_,fun i=>(eq' i).trans (h.last i),
    h.ref,fun j t=>?_,h.chosen⟩
  · rw [←h.first i]
    simp only [move183,eq]
  simp only [eq]
  exact h.row j t

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Separate202 (ord:J→ι) (tag:ι→Fin 3):Prop:=∀j,tag (ord j)≠2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Marked202 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (D:ι→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (i:Extra91 s z):Prop:=
  (∃u,tag u=2 ∧ move183 C D u=extra i ∧ Z u=Pi.single (dir91 m i) 1) ∨
  (∃k,toG k=g ∧ tag (pt k)=2 ∧ (g=A (blk (pt k)) ∨ g=B (blk (pt k))) ∧
    tag (p k)=0 ∧ tag (q k)=1 ∧ D (q k)-D (p k)=extra i ∧ Z (pt k)=Pi.single (dir91 m i) 1)

omit [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Marked202.change {D:ι→Fin K→ℂ} {C':Matrix ι ι ℂ} {Z₁:ι→Fin (m+2)→ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {i:Extra91 s z}
    (h:Marked202 blk tag A B pt p q toG g D Z' C extra i)
    (eq:∀t,tag t=2→C' t=C t) (eq':∀t,tag t=2→Z₁ t=Z' t):
    Arg199 blk tag A B pt p q toG g D Z₁ C' extra i:=by
  rcases h with ⟨t,mk,dr,v⟩|⟨k,d,mk,w,hp,hq,e,v⟩
  · refine .inl ⟨t,?_,(eq' t mk).trans v⟩
    rw [←dr]
    simp only [move183,eq t mk]
  exact .inr ⟨k,d,mk,w,hp,hq,e,(eq' _ mk).trans v⟩

end
end RectangularH3.U2Jan
end

/- U2Split188 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {J:Type*} [Fintype J]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def blend188 (v:J→ℂ):MvPolynomial J ℂ:=∑j,X j * C (v j)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem at188 [DecidableEq J] (v:J→ℂ) (i:J):
    eval (Pi.single i 1) (blend188 v)=v i:=by
  simp [blend188,map_sum,Pi.single_apply,ite_mul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def matrix188 (R:J→Matrix ι ι ℂ):Matrix ι ι (MvPolynomial J ℂ):=
  Matrix.of fun u v=>blend188 fun j=>R j u v

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sparse188 [DecidableEq J] (blk:ι→Fin a) (tag:ι→Fin 3) (R:J→Matrix ι ι ℂ) (i:J)
    (e:Sparse183 blk tag (R i)):
    change186 blk tag (Pi.single i 1) (matrix188 R)=R i:=by
  ext u v
  simp only [change186,matrix188,Matrix.of_apply,at188]
  split
  · rfl
  next h=>exact (not_not.mp (fun hz=>h (e u v hz))).symm

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def mix188 (S:J→ι→Fin b→ℂ) (t:ι) (k:Fin b):MvPolynomial J ℂ:=
  blend188 fun j=>S j t k

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sample188 [DecidableEq J] (S:J→ι→Fin b→ℂ) (i:J):
    (fun t=>evV (Pi.single i 1) (mix188 S t))=S i:=by
  funext t k
  simp only [evV,mix188,at188]

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem linear188 (D:ι→E) (φ:J→E→ₗ[ℂ](Fin b→ℂ)) (x:J→ℂ):
    (fun t=>evV x (mix188 (fun j=>φ j ∘ D) t))=(∑j,x j • φ j) ∘ D:=by
  funext t k
  simp only [evV,mix188,blend188,map_sum,map_mul,eval_X,eval_C,Function.comp_apply,
    Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]

omit [Fintype ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sparseId188 (blk:ι→Fin a) (tag:ι→Fin 3):Sparse183 blk tag (1:Matrix ι ι ℂ):=by
  intro j i h
  by_cases he:j=i
  · simp [he]
  simp [he] at h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fixed188 (D:ι→E):move183 (1:Matrix ι ι ℂ) D=D:=by
  funext j
  simp [move183,Matrix.one_apply,ite_smul]

end
end RectangularH3.U2Jan
end

/- U2Split189 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable [Fintype κ]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Diagram185.complete {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3}
    {pt p q:κ→ι} {toG:κ→Fin a} {D:ι→E}
    (d:Diagram185 blk nxt A B tag pt p q toG D) (uo vsc:ι→ℂ)
    (dist:∀j u,j≠u→blk j=blk u→tag j=tag u→uo j≠uo u)
    (hF:∀u,∃φ:E→ₗ[ℂ](Fin b→ℂ),full187 blk nxt u (φ ∘ D))
    (hG:∀g,∃(φ:E→ₗ[ℂ](Fin b→ℂ)) (C:Matrix ι ι ℂ) (z:ι→Fin c→ℂ),
       Sparse183 blk tag C ∧ hit187 blk nxt A B tag uo vsc pt p q toG g (φ ∘ D) C z):
    ComplexSpanD a b c (Fintype.card ι):=by
  classical
  choose θ f using hF
  choose ψ T v spec using hG
  let φ:ι ⊕ Fin a→E→ₗ[ℂ](Fin b→ℂ):=Sum.elim θ ψ
  let R:ι ⊕ Fin a→Matrix ι ι ℂ:=Sum.elim (fun _=>1) T
  let Z:ι ⊕ Fin a→ι→Fin c→ℂ:=Sum.elim (fun _=>0) v
  have sp:∀j,Sparse183 blk tag (R j):=by
    rintro (j|g)
    · exact sparseId188 _ _
    exact (spec g).1
  refine poly187 blk nxt A B tag uo vsc pt p q toG (mix188 (fun j=>φ j ∘ D))
    (matrix188 R) (mix188 Z) dist ⟨1,one_ne_zero,fun x _=>?_⟩ (fun u=>?_) (fun g=>?_)
  · dsimp only
    rw [linear188]
    have w : (∑j,⇑(x j • φ j))=⇑(∑j,x j • φ j : E→ₗ[ℂ](Fin b→ℂ)):=by
      funext y
      simp only [Finset.sum_apply,LinearMap.sum_apply]
    rw [w]
    exact d.transform _
  · refine ⟨Pi.single (Sum.inl u) 1,?_⟩
    rw [sample188,sparse188 _ _ R _ (sp _)]
    change full187 blk nxt u (move183 1 (θ u ∘ D))
    rw [fixed188]
    exact f u
  refine ⟨Pi.single (Sum.inr g) 1,?_⟩
  rw [sample188,sample188,sparse188 _ _ R _ (sp _)]
  exact (spec g).2

end
end RectangularH3.U2Jan
end

/- U2Split190 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {Λ:Type*} [DecidableEq Λ]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def block190 (blk:ι→Fin a) (D:ι→E) (g:Fin a):Submodule ℂ E:=
  span ℂ (D '' {j | blk j=g})

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Covers190 (blk:ι→Fin a) (nxt:Fin a→Fin a) (D:ι→Λ→ℂ) (u:ι) (b:ℕ):Prop:=
  ∃e:Fin b ↪ Λ,∀i,Pi.single (e i) (1:ℂ) ∈ block190 blk D (blk u) ⊔ block190 blk D (nxt (blk u))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def read190 (e:Fin b ↪ Λ):(Λ→ℂ)→ₗ[ℂ](Fin b→ℂ) where
  toFun:=fun y=>y ∘ e
  map_add':=by intros;rfl
  map_smul':=by intros;rfl

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cover190 (blk:ι→Fin a) (nxt:Fin a→Fin a) (D:ι→Λ→ℂ) (u:ι)
    (v:Covers190 blk nxt D u b):∃φ:(Λ→ℂ)→ₗ[ℂ](Fin b→ℂ),full187 blk nxt u (φ ∘ D):=by
  obtain ⟨e,t⟩:=v
  let φ:=read190 e
  refine ⟨φ,?_⟩
  unfold full187
  have on (i:Fin b):φ (Pi.single (e i) (1:ℂ))=Pi.single i 1:=by
    funext j
    change (Pi.single (e i) (1:ℂ):Λ→ℂ) (e j)=_
    simp [Pi.single_apply,e.injective.eq_iff]
  rw [Set.image_comp,Set.image_comp,← Submodule.map_span,← Submodule.map_span,←Submodule.map_sup]
  rw [eq_top_iff]
  intro y _
  have r:y=∑i,y i • Pi.single i (1:ℂ):=by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [r]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact ⟨_,t i,on i⟩

end
end RectangularH3.U2Jan
end

/- U2Split192 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {m K:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Enough192 (U:Submodule ℂ E) (ψ:E→ₗ[ℂ](Fin K→ℂ)) (m:ℕ):Prop:=
  ∃χ:E→ₗ[ℂ](Fin m→ℂ),∀v,∃x∈U,ψ x=0 ∧ χ x=v

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem first192 (blk:ι→Fin a) (tag:ι→Fin 3) (C:Matrix ι ι ℂ) (D:ι→E) (g:Fin a)
    (ψ:E→ₗ[ℂ](Fin K→ℂ)) (size:b=m+K)
    (h:Sparse183 blk tag C) (nz:C.det≠0) (v:Enough192 (block190 blk D g) ψ m):
    ∃(φ:E→ₗ[ℂ](Fin b→ℂ)) (P:Matrix (Fin K) (Fin b) ℂ),
      (∀y,P.mulVec y=0→y∈block190 blk (move183 C (φ ∘ D)) g) ∧
      P.mulVec ∘ move183 C (φ ∘ D)=move183 C (ψ ∘ D):=by
  obtain ⟨χ,hχ⟩:=v
  let e:Fin m ⊕ Fin K ≃ Fin b:=Fintype.equivOfCardEq (by simp [size])
  let φ:E→ₗ[ℂ](Fin b→ℂ):=
    { toFun:=fun x j=>Sum.elim (χ x) (ψ x) (e.symm j)
      map_add':=by
        intro x y
        funext j
        obtain ⟨(u|u),rfl⟩:=e.surjective j <;>simp
      map_smul':=by
        intro r y
        funext j
        obtain ⟨(u|u),rfl⟩:=e.surjective j <;>simp }
  let L:(Fin b→ℂ)→ₗ[ℂ](Fin K→ℂ):=
    { toFun:=fun v j=>v (e (.inr j))
      map_add':=by intros;rfl
      map_smul':=by intros;rfl }
  have back (x:E):L (φ x)=ψ x:=by
    funext i
    change Sum.elim (χ x) (ψ x) (e.symm (e (.inr i)))=_
    simp
  refine ⟨φ,LinearMap.toMatrix' L,fun y hy=>?_,?_⟩
  · rw [LinearMap.toMatrix'_mulVec] at hy
    obtain ⟨x,hx,h0,h1⟩:=hχ (fun i=>y (e (.inl i)))
    have eq:φ x=y:=by
      funext j
      obtain ⟨(u|u),rfl⟩:=e.surjective j
      · simp [φ,h1]
      have hz:y (e (.inr u))=0:=congrFun hy u
      simp [φ,h0,hz]
    have z:=inherit184 blk tag C h (φ ∘ D) g (φ x) (map185 φ D _ _ hx)
    rw [eq] at z
    have r:=Submodule.smul_mem _ (C.det)⁻¹ z
    rwa [smul_smul,inv_mul_cancel₀ nz,one_smul] at r
  funext j
  simp only [Function.comp_apply,move183,LinearMap.toMatrix'_mulVec,map_sum,map_smul,back]

end
end RectangularH3.U2Jan
end

/- U2Split193 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {K l m:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def zset193 (blk:ι→Fin a) (nxt:Fin a→Fin a) (g:Fin a):Set ι:=
  {t|blk t=g ∨ nxt (blk t)=g}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem reduce193 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a)
    (g:Fin a) (D:ι→E) (ψ:E→ₗ[ℂ](Fin K→ℂ)) (C:Matrix ι ι ℂ) (Z:ι→Fin l→ℂ)
    (size:b=m+K) [Fintype (zset193 blk nxt g)] (fit:c=Fintype.card (zset193 blk nxt g)+l)
    (h:Sparse183 blk tag C) (nz:C.det≠0) (v:Enough192 (block190 blk D g) ψ m)
    (zero:∀i,i∈zset193 blk nxt g→Z i=0)
    (full:short191 blk tag A B uo vsc pt p q toG g (move183 C (ψ ∘ D)) Z C=⊤):
    ∃(φ:E→ₗ[ℂ](Fin b→ℂ)) (z:ι→Fin c→ℂ),
       hit187 blk nxt A B tag uo vsc pt p q toG g (φ ∘ D) C z:=by
  obtain ⟨φ,P,hP,eq⟩:=first192 blk tag C D g ψ size h nz v
  obtain ⟨z,Q,s,hQ,eq'⟩:=drop62 (zset193 blk nxt g) fit Z zero
  refine ⟨φ,z,project191 blk nxt A B tag uo vsc pt p q toG g (φ ∘ D) C z P Q s hP hQ ?_⟩
  have e:Q.mulVec ∘ z=Z:=funext eq'
  rw [eq,e]
  exact full

end
end RectangularH3.U2Jan
end

/- U2Split194 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] {a b c:Nat}
open MvPolynomial
variable {Λ:Type*} [DecidableEq Λ] {K m:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem enough194 (U:Submodule ℂ (Λ→ℂ)) (ψ:(Λ→ℂ)→ₗ[ℂ](Fin K→ℂ))
    (e:Fin m ↪ Λ)
    (t:∀i,Pi.single (e i) (1:ℂ)∈U)
    (z:∀i,ψ (Pi.single (e i) 1)=0):
    Enough192 U ψ m:=by
  refine ⟨read190 e,fun v=>⟨∑i,v i • (Pi.single (e i) 1:Λ→ℂ),
    Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (t i)),?_,?_⟩⟩
  · simp only [map_sum,map_smul,z,smul_zero,sum_const_zero]
  funext j
  change (∑i,v i • (Pi.single (e i) 1:Λ→ℂ)) (e j)=v j
  simp [Finset.sum_apply,Pi.single_apply,e.injective.eq_iff,mul_ite]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def expand194 [Fintype Λ] (Y:Λ→Fin K→ℂ):(Λ→ℂ)→ₗ[ℂ](Fin K→ℂ) where
  toFun:=fun v=>∑i,v i • Y i
  map_add':=by intros;simp [add_smul,sum_add_distrib]
  map_smul':=by intros;simp [Finset.smul_sum,smul_smul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem expand194_single [Fintype Λ] (Y:Λ→Fin K→ℂ) (i:Λ):
    expand194 Y (Pi.single i 1)=Y i:=by
  change (∑j,(Pi.single i 1:Λ→ℂ) j • Y j)=_
  simp [Pi.single_apply,ite_smul]

end
end RectangularH3.U2Jan
end

/- U2Split195 -/
section
open RectangularH3
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {σ I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a b c:Nat}
variable {Λ:Type} [Fintype Λ] [DecidableEq Λ]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Cell195 (b c:ℕ) (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a):Prop:=
  ∃(m K l:ℕ) (e:Fin m↪Λ) (Y:Λ→Fin K→ℂ) (C:Matrix ι ι ℂ) (Z:ι→Fin l→ℂ),
    b=m+K ∧ c=Nat.card (zset193 blk nxt g)+l ∧
    (∀i,Pi.single (e i) (1:ℂ)∈block190 blk D g) ∧ (∀i,Y (e i)=0) ∧
    Sparse183 blk tag C ∧ C.det≠0 ∧ (∀i,i∈zset193 blk nxt g→Z i=0) ∧
    short191 blk tag A B uo vsc pt p q toG g (move183 C (expand194 Y ∘ D)) Z C=⊤

variable [Fintype κ] {r:ℕ}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem grid195 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (uo vsc:ι→ℂ) (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ)
    (cnt:Fintype.card ι=r)
    (d:Diagram185 blk nxt A B tag pt p q toG D)
    (dist:∀j u,j≠u→blk j=blk u→tag j=tag u→uo j≠uo u)
    (hF:∀u,Covers190 blk nxt D u b)
    (cells:∀g,Cell195 b c blk nxt A B tag uo vsc pt p q toG D g):
    GridSpan a b c r:=by
  classical
  have big:ComplexSpanD a b c (Fintype.card ι):=by
    apply d.complete uo vsc dist (fun u=>cover190 _ _ _ u (hF u))
    intro g
    obtain ⟨m,K,l,e,Y,C,Z,sz,ht,ok,zero,h,nz,z0,top⟩:=cells g
    have en:Enough192 (block190 blk D g) (expand194 Y) m:=by
      apply enough194 _ _ e ok
      intro i
      rw [expand194_single,zero]
    rw [Nat.card_eq_fintype_card] at ht
    obtain ⟨φ,z,v⟩:=reduce193 blk nxt A B tag uo vsc pt p q toG g D _ C Z sz ht h nz en z0 top
    exact ⟨φ,C,z,h,v⟩
  rw [cnt] at big
  exact CriticalReduction.bounded_of_witness big

end
end RectangularH3.U2Jan
end

/- U2Split203 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Layout203 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3) (uo vsc:ι→ℂ)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (D:ι→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ)
    (U:Pack77 P h K (m+2) ℂ) (V:Pack77 Q h' K (m+2) ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (ord:J↪ι) (y:I→Fin K→ℂ) (slots:J→Finset I):Prop where
  first:∃e r,Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C U e r ∧ ∀i j,ord j≠e i
  second:∃e r,Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C V e r ∧ ∀i j,ord j≠e i
  stars:∀i,Marked202 blk tag A B pt p q toG g D Z C extra i
  zero:∀i,i∈zset193 blk nxt g→Z i=0
  sep:Separate202 ord tag
  free:∀j,ord j∉zset193 blk nxt g
  allowed:∀j i,i∈slots j→y i∈avail201 blk tag D (ord j)
  sparse:Sparse183 blk tag C
  nz:C.det≠0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Layout203.full [Fintype J]
    {D:ι→Fin K→ℂ} {U:Pack77 P h K (m+2) ℂ} {V:Pack77 Q h' K (m+2) ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {R:J→Fin K→ℂ} {T:J→Fin (m+2)→ℂ}
    {ord:J↪ι} {y:I→Fin K→ℂ} {slots:J→Finset I}
    (fit:Layout203 blk nxt A B tag uo vsc pt p q toG g D Z' C U V extra ord y slots)
    (ok:∀j,R j∈allowed96 y (slots j))
    (top:added91 U V extra ⊔ span ℂ (Set.range (fun j=>tensor (R j) (T j)))=⊤):
    ∃(M:Matrix ι ι ℂ) (W:ι→Fin (m+2)→ℂ),Sparse183 blk tag M ∧ M.det≠0 ∧
      (∀i,i∈zset193 blk nxt g→W i=0) ∧
      short191 blk tag A B uo vsc pt p q toG g (move183 M D) W M=⊤:=by
  have h:∀j,R j∈avail201 blk tag D (ord j):=by
    intro j
    have e:allowed96 y (slots j)≤avail201 blk tag D (ord j):=by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact fit.allowed _ _ hi
    exact e (ok j)
  obtain ⟨M,sp,nz,hit,eq⟩:=alter201 C fit.sparse fit.nz D ord R T _ h top
  obtain ⟨W,hw,ew⟩:=patch106 (V:=fun _=>Fin (m+2)→ℂ) ord T Z'
  refine ⟨M,W,sp,nz,fun i hv=>?_,?_⟩
  · exact (ew i (fun j he=>fit.free j (he.symm ▸ hv))).trans (fit.zero i hv)
  obtain ⟨u,r,left,noL⟩:=fit.first
  obtain ⟨v,t,right,noR⟩:=fit.second
  have apart:∀i,tag i=2→∀j,ord j≠i:=fun i hi j he=>fit.sep j (he.symm ▸ hi)
  have fin:Fits199 blk tag A B uo vsc pt p q toG g D W M U V extra (fun j=>move183 M D (ord j)) T:=by
    refine ⟨⟨u,r,left.change (fun i=>eq _ (noL i)) (fun i=>ew _ (noL i))⟩,
      ⟨v,t,right.change (fun i=>eq _ (noR i)) (fun i=>ew _ (noR i))⟩,?_,fun j=>⟨ord j,rfl,hw j⟩⟩
    exact fun i=>(fit.stars i).change (fun u h=>eq _ (apart u h)) (fun u h=>ew _ (apart u h))
  exact fin.full sp nz hit

end
end RectangularH3.U2Jan
end

/- U2Split204 -/
section
open RectangularH3
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Dist204 (blk:ι→Fin a) (tag:ι→Fin 3) (uo:ι→ℂ):Prop:=
  ∀j u,j≠u→blk j=blk u→tag j=tag u→uo j≠uo u

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Same204 (blk:ι→Fin a) (tag:ι→Fin 3) (A B:Fin a→Fin a)
    (g:Fin a) (s t:ι→ℂ):Prop:=
  ∀i,out181 tag blk A B i=g→t i=s i

omit [Fintype ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Active198.parameters {U:Pack77 P h K l ℂ} {e:Fin P↪ι} {r:Fin h→ι} {s v:ι→ℂ}
    (h:Active198 blk tag A B uo vsc pt p q toG g Y Z C U e r)
    (hs:Same204 blk tag A B g uo s) (hv:Same204 blk tag A B g vsc v):
    Active198 blk tag A B s v pt p q toG g Y Z C U e r:=
  ⟨h.mono,h.norm,h.send,fun i=>(hs _ (h.send i)).trans (h.slopes i),
    fun i=>(hv _ (h.send i)).trans (h.speeds i),h.first,h.last,h.ref,h.row,h.chosen⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Layout203.parameters {V₀:ι→Fin K→ℂ}
    {U:Pack77 P h K (m+2) ℂ} {V:Pack77 Q h' K (m+2) ℂ}
    {extra:Extra91 s z→Fin K→ℂ} {ord:J↪ι} {y:I→Fin K→ℂ} {slots:J→Finset I} {s v:ι→ℂ}
    (fit:Layout203 blk nxt A B tag uo vsc pt p q toG g V₀ Z' C U V extra ord y slots)
    (hs:Same204 blk tag A B g uo s) (hv:Same204 blk tag A B g vsc v):
    Layout203 blk nxt A B tag s v pt p q toG g V₀ Z' C U V extra ord y slots:=by
  obtain ⟨e,r,h,o⟩:=fit.first
  obtain ⟨e',r',h',o'⟩:=fit.second
  exact ⟨⟨e,r,h.parameters hs hv,o⟩,⟨e',r',h'.parameters hs hv,o'⟩,
    fit.stars,fit.zero,fit.sep,fit.free,fit.allowed,fit.sparse,fit.nz⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Ready204 (b c:ℕ) (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a):Prop:=
  ∃(s v:ι→ℂ),Dist204 blk tag s ∧
    ∀u w,Same204 blk tag A B g s u→Same204 blk tag A B g v w→
      Cell195 b c blk nxt A B tag u w pt p q toG D g

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem finish204 [Fintype κ] {r:ℕ}
    (cnt:Fintype.card ι=r)
    (d:Diagram185 blk nxt A B tag pt p q toG D)
    (hF:∀u,Covers190 blk nxt D u b)
    (cells:∀g,Ready204 b c blk nxt A B tag pt p q toG D g):
    GridSpan a b c r:=by
  choose s v dist cell using cells
  let dst:=out181 tag blk A B
  refine grid195 blk nxt A B tag (fun i=>s (dst i) i) (fun i=>v (dst i) i)
    pt p q toG D cnt d ?_ hF (fun g=>cell g _ _ ?_ ?_)
  · intro i j ne e h
    have eq:dst j=dst i:=by simp only [dst,out181,e,h]
    rw [eq]
    exact dist _ i j ne e h
  · intro i e
    exact congrArg (fun x=>s x i) (show dst i=g from e)
  intro i e
  exact congrArg (fun x=>v x i) (show dst i=g from e)

end
end RectangularH3.U2Jan
end

/- U2Split205 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Can205 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a)
    (P h Q h' K m s z:ℕ) (e:Fin n↪Λ) (slots:J→Finset I):Prop:=
  ∀(U:Pack77 P h K (m+2) ℂ) (V:Pack77 Q h' K (m+2) ℂ) (extra:Extra91 s z→Fin K→ℂ) (y:I→Fin K→ℂ),
   U.Proper→V.Proper→
    ∃(Y:Λ→Fin K→ℂ) (Z:ι→Fin (m+2)→ℂ) (C:Matrix ι ι ℂ) (ord:J↪ι) (u v:ι→ℂ),
      (∀i,Y (e i)=0) ∧ Dist204 blk tag u ∧
      Layout203 blk nxt A B tag u v pt p q toG g (expand194 Y ∘ D) Z C U V extra ord y slots

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ready205 [DecidableEq I] [Fintype I] [Fintype J] (e:Fin n↪Λ) (slots:J→Finset I)
    (size:b=n+K) (fit:c=Nat.card (zset193 blk nxt g)+(m+2))
    (basis:∀i,Pi.single (e i) (1:ℂ)∈block190 blk D g) (hp:h+1≤P) (hq:h'+1≤Q)
    (cond:Cond95 P h Q h' K m s z slots)
    (make:Can205 blk nxt A B tag pt p q toG D g P h Q h' K m s z e slots):
    Ready204 b c blk nxt A B tag pt p q toG D g:=by
  obtain ⟨U,V,extra,y,R,T,hU,hV,ok,top⟩:=eq84_96 hp hq slots cond
  obtain ⟨Y,Z,C,ord,u,v,zero,dist,layout⟩:=make U V extra y hU hV
  refine ⟨u,v,dist,fun u' v' hu hv=>?_⟩
  obtain ⟨M,W,sp,nz,w0,full⟩:=(layout.parameters hu hv).full ok top
  exact ⟨n,K,m+2,e,Y,M,W,size,fit,basis,zero,sp,nz,w0,full⟩

end
end RectangularH3.U2Jan
end

/- U2Split206 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {P Q:ℕ}

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fill206 {O:Type} (e:Fin P↪ι) (f:Fin Q↪ι) (off:∀i j,e i≠f j)
    (u:Fin P→O) (v:Fin Q→O) (init:ι→O):
    ∃w:ι→O,(∀i,w (e i)=u i) ∧ (∀j,w (f j)=v j) ∧
       ∀t,(∀i,e i≠t)→(∀j,f j≠t)→w t=init t:=by
  obtain ⟨w,h,z⟩:=patch106 (V:=fun _=>O) f v init
  obtain ⟨x,g,y⟩:=patch106 (V:=fun _=>O) e u w
  exact ⟨x,g,fun j=>(y _ (fun i=>off i j)).trans (h j),fun t i j=>(y t i).trans (z t j)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem kill206 (C:Matrix ι ι ℂ) (e:Fin P↪ι) (U V:Matrix (Fin P) (Fin P) ℂ)
    (eq:U*V=1) (h:∀i,C (e i)=putRows103 e V i) (x:ι→ℂ) (hx:C.mulVec x=0):
    ∀i,x (e i)=0:=by
  have v:V.mulVec (x ∘ e)=0:=by
    funext i
    have s:=congrFun hx (e i)
    change (∑k,C (e i) k*x k)=0 at s
    rw [h,putRows103,pair102] at s
    exact s
  have z:U.mulVec (V.mulVec (x ∘ e))=0:=by rw [v,Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec,eq,Matrix.one_mulVec] at z
  exact fun i=>congrFun z i

omit [Fintype ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem supported206 (e:Fin P↪ι) (U:Matrix (Fin P) (Fin P) ℂ)
    (hb:∀i j,blk (e i)=blk (e j)) (ht:∀i j,tag (e i)=tag (e j))
    (i:Fin P) (t:ι) (v:putRows103 e U i t≠0):blk (e i)=blk t ∧ tag (e i)=tag t:=by
  by_cases he:∃j,e j=t
  · obtain ⟨j,rfl⟩:=he
    exact ⟨hb i j,ht i j⟩
  exact (v (show (∑j,if e j=t then U i j else 0)=0 from
    sum_eq_zero (fun j _=>if_neg (not_exists.mp he j)))).elim

end
end RectangularH3.U2Jan
end

/- U2Split207 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {P Q:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def mono207 (blk:ι→Fin a) (tag:ι→Fin 3) (e:Fin P↪ι):Prop:=
  (∀i j,blk (e i)=blk (e j)) ∧ ∀i j,tag (e i)=tag (e j)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem combine207 (blk:ι→Fin a) (tag:ι→Fin 3) (e:Fin P↪ι) (f:Fin Q↪ι)
    (off:∀i j,e i≠f j) (he:mono207 blk tag e) (hf:mono207 blk tag f)
    (R:Matrix (Fin P) (Fin P) ℂ) (S:Matrix (Fin Q) (Fin Q) ℂ) (hr:R.det≠0) (hs:S.det≠0):
    ∃C:Matrix ι ι ℂ,Sparse183 blk tag C ∧ C.det≠0 ∧
       (∀i,C (e i)=putRows103 e R⁻¹ i) ∧ (∀j,C (f j)=putRows103 f S⁻¹ j) ∧
       ∀t,(∀i,e i≠t)→(∀j,f j≠t)→C t=Pi.single t 1:=by
  obtain ⟨w,u,v,z⟩:=fill206 e f off (putRows103 e R⁻¹) (putRows103 f S⁻¹)
    (fun t=>Pi.single t 1)
  let M:Matrix ι ι ℂ:=Matrix.of w
  refine ⟨M,?_,?_,u,v,z⟩
  · intro i j
    change w i j≠0→_
    by_cases i1:∃l,e l=i
    · obtain ⟨l,rfl⟩:=i1
      rw [u]
      exact supported206 e _ he.1 he.2 _ _
    by_cases i2:∃l,f l=i
    · obtain ⟨l,rfl⟩:=i2
      rw [v]
      exact supported206 f _ hf.1 hf.2 _ _
    rw [z i (not_exists.mp i1) (not_exists.mp i2)]
    by_cases eq:j=i
    · simp [eq]
    simp [eq]
  intro bad
  obtain ⟨x,nx,hx⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have a1:=kill206 M e R R⁻¹ (Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hr)) u x hx
  have a2:=kill206 M f S S⁻¹ (Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hs)) v x hx
  apply nx
  funext i
  by_cases i1:∃l,e l=i
  · obtain ⟨l,rfl⟩:=i1
    exact a1 l
  by_cases i2:∃l,f l=i
  · obtain ⟨l,rfl⟩:=i2
    exact a2 l
  have b:=congrFun hx i
  change (∑j,w i j*x j)=0 at b
  rw [z i (not_exists.mp i1) (not_exists.mp i2)] at b
  simpa [Pi.single_apply,ite_mul] using b

end
end RectangularH3.U2Jan
end

/- U2Split208 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {P Q:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def entire208 (blk:ι→Fin a) (tag:ι→Fin 3) (e:Fin P↪ι):Prop:=
  ∀i t,blk (e i)=blk t→tag (e i)=tag t→∃j,e j=t

omit [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem slopes208 (blk:ι→Fin a) (tag:ι→Fin 3) (e:Fin P↪ι) (f:Fin Q↪ι) (off:∀i j,e i≠f j)
    (he:entire208 blk tag e) (hf:entire208 blk tag f)
    (s:Fin P→ℂ) (t:Fin Q→ℂ) (injS:Function.Injective s) (it:Function.Injective t):
    ∃u:ι→ℂ,(∀i,u (e i)=s i) ∧ (∀j,u (f j)=t j) ∧
      ∀i j,i≠j→blk i=blk j→tag i=tag j→u i≠u j:=by
  let fallback:ι→ℂ:=fun i=>((Fintype.equivFin ι i).val:ℂ)
  have inject:Function.Injective fallback:=by
    intro i j h
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    exact Nat.cast_injective (R:=ℂ) h
  obtain ⟨u,v,w,z⟩:=fill206 e f off s t fallback
  refine ⟨u,v,w,fun i j ne hb ht eq=>?_⟩
  by_cases ei:∃k,e k=i
  · obtain ⟨k,rfl⟩:=ei
    obtain ⟨l,rfl⟩:=he k j hb ht
    rw [v,v] at eq
    exact ne (congrArg e (injS eq))
  by_cases fi:∃k,f k=i
  · obtain ⟨k,rfl⟩:=fi
    obtain ⟨l,rfl⟩:=hf k j hb ht
    rw [w,w] at eq
    exact ne (congrArg f (it eq))
  have ej:∀k,e k≠j:=by
    rintro k rfl
    exact ei (he k _ hb.symm ht.symm)
  have fj:∀k,f k≠j:=by
    rintro k rfl
    exact fi (hf k _ hb.symm ht.symm)
  rw [z _ (not_exists.mp ei) (not_exists.mp fi),z _ ej fj] at eq
  exact ne (inject eq)

end
end RectangularH3.U2Jan
end

/- U2Split209 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {P h:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Side209 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (g:Fin a) (e:Fin P↪ι) (d:Fin h↪Fin P):Prop where
  uniform:mono207 blk tag e
  all:entire208 blk tag e
  norm:∀i,tag (e i)≠2
  send:∀i,out181 tag blk A B (e i)=g
  clear:∀i,blk (e i)≠g ∧ nxt (blk (e i))≠g
  chosen:∀j i,∃k,pt k=e i ∧ toG k=g ∧
    ((p k=e (d j) ∧ tag (q k)≠tag (e i)) ∨ (q k=e (d j) ∧ tag (p k)≠tag (e i)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def demand209 (R:Matrix (Fin P) (Fin P) ℂ) (U:Pack77 P h K l ℂ) (j:Fin P):Fin K→ℂ:=
  ∑i,R j i • U.Y i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Side209.install {e:Fin P↪ι} {d:Fin h↪Fin P} {R:Matrix (Fin P) (Fin P) ℂ}
    {U:Pack77 P h K l ℂ} {D:ι→Fin K→ℂ}
    (v:Side209 blk nxt A B tag pt p q toG g e d)
    (nz:R.det≠0) (row:∀j,R (d j)=U.W j)
    (hc:∀i,C (e i)=putRows103 e R⁻¹ i)
    (hs:∀i,uo (e i)=U.s i) (hv:∀i,vsc (e i)=U.v i) (hz:∀i,Z (e i)=U.z i)
    (hd:∀i,D (e i)=demand209 R U i):
    Active198 blk tag A B uo vsc pt p q toG g (move183 C D) Z C U e (e ∘ d):=by
  have right:=Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr nz)
  have left:=Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr nz)
  refine ⟨v.uniform.2,v.norm,v.send,hs,hv,?_,hz,?_,?_,v.chosen⟩
  · intro i
    unfold move183
    rw [hc]
    exact draw103 e R R⁻¹ left U.Y D hd i
  · exact fun j i=>⟨v.uniform.1 i (d j),v.uniform.2 i (d j)⟩
  intro j t
  simp only [←row,hc]
  exact decode103 e R R⁻¹ right (d j) t

end
end RectangularH3.U2Jan
end

/- U2Split210 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [Fintype Λ] {D:ι→Λ→ℂ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Star210 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a)
    (m:ℕ) (w:Extra91 s z→ι) (G:Extra91 s z→Λ→ℂ):Prop where
  star:∀i,tag (w i)=2
  safe:∀i,blk (w i)≠g ∧ nxt (blk (w i))≠g
  agree:∀i j,w i=w j→dir91 m i=dir91 m j
  mode:∀i,G i=D (w i) ∨ ∃k,toG k=g ∧ pt k=w i ∧
    (g=A (blk (w i)) ∨ g=B (blk (w i))) ∧ tag (p k)=0 ∧ tag (q k)=1 ∧
    G i=D (q k)-D (p k)

variable {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Star210.base (c:Star210 blk nxt A B tag pt p q toG D g m w G):
    ∃Z:ι→Fin (m+2)→ℂ,(∀i,Z (w i)=Pi.single (dir91 m i) 1) ∧
      ∀t,blk t=g ∨ nxt (blk t)=g→Z t=0:=by
  classical
  let Z:ι→Fin (m+2)→ℂ:=fun t=>if h:∃i,w i=t then Pi.single (dir91 m h.choose) 1 else 0
  refine ⟨Z,fun i=>?_,fun t ht=>?_⟩
  · have e:∃j,w j=w i:=⟨i,rfl⟩
    unfold Z
    rw [dif_pos e,c.agree _ i e.choose_spec]
  have ne:¬∃i,w i=t:=by
    rintro ⟨i,rfl⟩
    exact ht.elim (c.safe i).1 (c.safe i).2
  exact dif_neg ne

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Star210.realize (c:Star210 blk nxt A B tag pt p q toG D g m w G)
    (Y:Λ→Fin K→ℂ) (extra:Extra91 s z→Fin K→ℂ)
    (row:∀t,tag t=2→C t=Pi.single t 1) (hz:∀i,Z' (w i)=Pi.single (dir91 m i) 1)
    (hv:∀i,expand194 Y (G i)=extra i) (i:Extra91 s z):
    Marked202 blk tag A B pt p q toG g (expand194 Y ∘ D) Z' C extra i:=by
  have e:=hv i
  rcases c.mode i with plain|⟨k,kt,kp,act,hp,hq,diff⟩
  · refine .inl ⟨w i,c.star i,?_,hz i⟩
    rw [plain] at e
    simp [move183,row _ (c.star i),Pi.single_apply,ite_smul,e]
  rw [diff,map_sub] at e
  refine .inr ⟨k,kt,by rw [kp,c.star],by rw [kp];exact act,hp,hq,e,by rw [kp,hz]⟩

end
end RectangularH3.U2Jan
end

/- U2Split211 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Wires211 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (D:ι→Λ→ℂ) (g:Fin a)
    (e:Fin P↪ι) (f:Fin Q↪ι) (d:Fin h↪Fin P) (d':Fin h'↪Fin Q)
    (m:ℕ) (w:Extra91 s z→ι) (G:Extra91 s z→Λ→ℂ)
    (ord:J↪ι) (free:I→ι) (slots:J→Finset I):Prop where
  one:Side209 blk nxt A B tag pt p q toG g e d
  two:Side209 blk nxt A B tag pt p q toG g f d'
  diff:∀i j,e i≠f j
  marks:Star210 blk nxt A B tag pt p q toG D g m w G
  offL:∀i j,ord j≠e i
  offR:∀i j,ord j≠f i
  plain:Separate202 ord tag
  ext:∀j,blk (ord j)≠g ∧ nxt (blk (ord j))≠g
  reach:∀j i,i∈slots j→blk (ord j)=blk (free i) ∧ tag (ord j)=tag (free i)

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Wires211.third
    (c:Wires211 blk nxt A B tag pt p q toG D g e f d d' m w G ord free slots)
    (left:Fin P→Fin (m+2)→ℂ) (right:Fin Q→Fin (m+2)→ℂ):
    ∃Z:ι→Fin (m+2)→ℂ,(∀i,Z (e i)=left i) ∧ (∀i,Z (f i)=right i) ∧
      (∀i,Z (w i)=Pi.single (dir91 m i) 1) ∧ (∀t,blk t=g ∨ nxt (blk t)=g→Z t=0):=by
  obtain ⟨base,b,h⟩:=c.marks.base
  obtain ⟨Z,a1,a2,keep⟩:=fill206 e f c.diff left right base
  refine ⟨Z,a1,a2,fun i=>?_,fun t v=>?_⟩
  · have l:∀j,e j≠w i:=fun j he=>c.one.norm j (by rw [he,c.marks.star])
    have r:∀j,f j≠w i:=fun j he=>c.two.norm j (by rw [he,c.marks.star])
    rw [keep _ l r,b]
  have l:∀j,e j≠t:=by
    rintro j rfl
    exact v.elim (c.one.clear j).1 (c.one.clear j).2
  have r:∀j,f j≠t:=by
    rintro j rfl
    exact v.elim (c.two.clear j).1 (c.two.clear j).2
  rw [keep _ l r,h t v]

end
end RectangularH3.U2Jan
end

/- U2Split212 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

section
variable {M:Type} [Fintype M]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Free212 [DecidableEq M] (rows:M→Λ→ℂ):Prop:=
  ∀j,∃x:Λ→ℂ,∀i,(∑t,rows i t*x t)=if i=j then 1 else 0

omit [DecidableEq Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Free212.assign [DecidableEq M] {rows:M→Λ→ℂ} (v:Free212 rows)
    (targets:M→Fin K→ℂ):
    ∃Y:Λ→Fin K→ℂ,∀i,expand194 Y (rows i)=targets i:=by
  choose x ev using v
  refine ⟨fun t=>∑j,x j t • targets j,fun i=>?_⟩
  change (∑t,rows i t • ∑j,x j t • targets j)=_
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [←Finset.sum_smul,ev]
  simp [ite_smul]
end

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Index212 (n P Q s z:ℕ) (I:Type):=Fin n ⊕ Fin P ⊕ Fin Q ⊕ Extra91 s z ⊕ I

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def view212 (D:ι→Λ→ℂ) (idt:Fin n↪Λ) (e:Fin P↪ι) (f:Fin Q↪ι)
    (G:Extra91 s z→Λ→ℂ) (free:I→ι):Index212 n P Q s z I→Λ→ℂ:=
  Sum.elim (fun i=>Pi.single (idt i) 1) (Sum.elim (D ∘ e) (Sum.elim (D ∘ f) (Sum.elim G (D ∘ free))))

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fit212 [Fintype I] [DecidableEq I]
    (V:Free212 (view212 D idt e f G free))
    (left:Fin P→Fin K→ℂ) (right:Fin Q→Fin K→ℂ)
    (extra:Extra91 s z→Fin K→ℂ) (y:I→Fin K→ℂ):
    ∃Y:Λ→Fin K→ℂ,(∀i,Y (idt i)=0) ∧ (∀i,expand194 Y (D (e i))=left i) ∧
      (∀i,expand194 Y (D (f i))=right i) ∧ (∀i,expand194 Y (G i)=extra i) ∧
      (∀i,expand194 Y (D (free i))=y i):=by
  let values:Index212 n P Q s z I→Fin K→ℂ:=
    Sum.elim (fun _=>0) (Sum.elim left (Sum.elim right (Sum.elim extra y)))
  obtain ⟨Y,h⟩:=V.assign values
  refine ⟨Y,fun i=>?_,fun i=>h (.inr (.inl i)),fun i=>h (.inr (.inr (.inl i))),
    fun i=>h (.inr (.inr (.inr (.inl i)))),fun i=>h (.inr (.inr (.inr (.inr i))))⟩
  rw [←expand194_single Y (idt i)]
  exact h (.inl i)

end
end RectangularH3.U2Jan
end

/- U2Split213 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Wires211.make [Fintype I] [DecidableEq I]
    (c:Wires211 blk nxt A B tag pt p q toG D g e f d d' m w G ord free slots)
    (lin:Free212 (view212 D idt e f G free)):
    Can205 blk nxt A B tag pt p q toG D g P h Q h' K m s z idt slots:=by
  intro U V extra y hu hv
  obtain ⟨R,nr,rr⟩:=complete102 d U.W hu.2
  obtain ⟨S,ns,rs⟩:=complete102 d' V.W hv.2
  obtain ⟨C,sp,nz,ce,cf,bak⟩:=combine207 blk tag e f c.diff c.one.uniform c.two.uniform R S nr ns
  obtain ⟨Y,zero,ye,yf,ys,freeY⟩:=fit212 lin (demand209 R U) (demand209 S V) extra y
  obtain ⟨Z,ze,zf,zs,z0⟩:=c.third U.z V.z
  obtain ⟨u,ue,uf,dist⟩:=slopes208 blk tag e f c.diff c.one.all c.two.all U.s V.s hu.1 hv.1
  obtain ⟨v,ve,vf,_⟩:=fill206 e f c.diff U.v V.v (fun _=>0)
  have stars:∀t,tag t=2→C t=Pi.single t 1:=by
    intro t ht
    exact bak t (fun i eq=>c.one.norm i (by rw [eq,ht])) (fun i eq=>c.two.norm i (by rw [eq,ht]))
  refine ⟨Y,Z,C,ord,u,v,zero,dist,
    ⟨⟨e,e ∘ d,?_,c.offL⟩,⟨f,f ∘ d',?_,c.offR⟩,c.marks.realize Y extra stars zs ys,
       z0,c.plain,?_,?_,sp,nz⟩⟩
  · exact c.one.install nr rr ce ue ve ze ye
  · exact c.two.install ns rs cf uf vf zf yf
  · intro j t
    exact t.elim (c.ext j).1 (c.ext j).2
  intro j i hi
  exact subset_span ⟨free i,c.reach j i hi,freeY i⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Wires211.ready [Fintype I] [DecidableEq I] [Fintype J]
    (c₀:Wires211 blk nxt A B tag pt p q toG D g e f d d' m w G ord free slots)
    (lin:Free212 (view212 D idt e f G free))
    (size:b=n+K) (fit:c=Nat.card (zset193 blk nxt g)+(m+2))
    (basis:∀i,Pi.single (idt i) (1:ℂ)∈block190 blk D g)
    (hp:h+1≤P) (hq:h'+1≤Q) (cond:Cond95 P h Q h' K m s z slots):
    Ready204 b c blk nxt A B tag pt p q toG D g:=
  ready205 idt slots size fit basis hp hq cond (c₀.make lin)

end
end RectangularH3.U2Jan
end

/- U2Split214 -/
section
open Finset Submodule Module
namespace RectangularH3.U2Jan
noncomputable section
variable {M Λ:Type} [Fintype M] [DecidableEq M] [Fintype Λ]

omit [DecidableEq M] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dot214 [DecidableEq Λ] (r:Λ→ℂ) (p:M↪Λ) (x:M→ℂ):
    (∑i,r i * ∑j,if p j=i then x j else 0)=∑j,r (p j)*x j:=by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  simp [mul_ite]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Two214 (rows:M→Λ→ℂ) (p:M↪Λ):Prop where
  pivot:∀i,rows i (p i)≠0
  stop:∀i j,i≠j→ rows i (p j)≠0→∀k,k≠i→ rows k (p i)=0

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Two214.free {rows:M→Λ→ℂ} {p:M↪Λ} (h:Two214 rows p):Free212 rows:=by
  classical
  intro j
  let v:M→ℂ:=fun i=>if i=j then (rows j (p j))⁻¹
      else -(rows i (p j)*(rows j (p j))⁻¹)/rows i (p i)
  refine ⟨fun t=>∑i,if p i=t then v i else 0,fun i=>?_⟩
  rw [dot214]
  have rest (k:M) (hne:k≠i) (hn:k≠j):rows i (p k)*v k=0:=by
    by_cases z:rows k (p j)=0
    · simp [v,hn,z]
    rw [h.stop k j hn z i (Ne.symm hne),zero_mul]
  by_cases ij:i=j
  · subst i
    rw [sum_eq_single j]
    · simp [v,h.pivot j]
    · exact fun k _ hk=>rest k hk hk
    simp
  have sub:({i,j}:Finset M)⊆univ:=subset_univ _
  rw [← sum_subset sub]
  · rw [sum_pair ij,if_neg ij]
    simp only [v,if_neg ij,if_pos rfl]
    rw [mul_div_cancel₀ _ (h.pivot i),neg_add_cancel]
  intro k _ hk
  simp only [mem_insert,mem_singleton,not_or] at hk
  exact rest k hk.1 hk.2

end
end RectangularH3.U2Jan
end

/- U2Split215 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def atom215 (x:Λ):Λ→ℂ:=Pi.single x 1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Reach215 (blk:ι→Fin a) (D:ι→Λ→ℂ) (g:Fin a) (x:Λ):Prop:=
  atom215 x∈block190 blk D g

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Pair215 (D:ι→Λ→ℂ) (i j:ι) (x z:Λ):Prop:=
  D i=atom215 x - atom215 z ∧ D j=atom215 x + atom215 z

omit [Fintype Λ] [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Pair215.eq {i j:ι} {x z:Λ} (h:Pair215 D i j x z):
    D i+D j=(2:ℂ) • atom215 x ∧ D j-D i=(2:ℂ) • atom215 z:=by
  rw [h.1,h.2,two_smul ℂ,two_smul ℂ]
  constructor <;>abel

omit [Fintype Λ] [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Pair215.reach {i j:ι} {x z:Λ} (h:Pair215 D i j x z)
    (u:blk i=g) (v:blk j=g):Reach215 blk D g x ∧ Reach215 blk D g z:=by
  have a:D i∈block190 blk D g:=subset_span ⟨i,u,rfl⟩
  have b:D j∈block190 blk D g:=subset_span ⟨j,v,rfl⟩
  have undo (w:Λ→ℂ) (hw:(2:ℂ) • w ∈ block190 blk D g):w∈block190 blk D g:=by
    have e:=Submodule.smul_mem _ (2:ℂ)⁻¹ hw
    rwa [inv_smul_smul₀ (by norm_num:(2:ℂ)≠0)] at e
  exact ⟨undo _ (h.eq.1 ▸ add_mem a b),undo _ (h.eq.2 ▸ sub_mem b a)⟩

omit [Fintype Λ] [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem diagram215
    (pos:∀k,blk (p k)=blk (pt k) ∧ tag (p k)=0 ∧ blk (q k)=blk (pt k) ∧ tag (q k)=1)
    (dest:∀k,tag (pt k)≠2→toG k=out181 tag blk A B (pt k))
    (cols:∀k,∃x z,Pair215 D (p k) (q k) x z ∧ Reach215 blk D (nxt (blk (pt k))) x ∧
      (tag (pt k)=2→∀g,g≠toG k→(g=A (blk (pt k)) ∨ g=B (blk (pt k)))→Reach215 blk D g z)):
    Diagram185 blk nxt A B tag pt p q toG D:=by
  refine ⟨pos,dest,fun k=>?_,fun k mk g ne hit=>?_⟩
  · obtain ⟨_,_,e,h,_⟩:=cols k
    rw [e.eq.1]
    exact Submodule.smul_mem _ _ h
  obtain ⟨_,_,e,_,h⟩:=cols k
  rw [e.eq.2]
  exact Submodule.smul_mem _ _ (h mk g ne hit)

end
end RectangularH3.U2Jan
end

/- U2Split216 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}

variable {M:Type} [Fintype M] [DecidableEq M]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Label216 (v:Λ→ℂ) (x:Λ):Prop:=∃s:ℂ,s≠0 ∧ v=s • atom215 x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Mixed216 (v:Λ→ℂ) (x z:Λ):Prop:=
  v=atom215 x - atom215 z ∨ v=atom215 x + atom215 z

omit [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Label216.test {v:Λ→ℂ} {x:Λ} (h:Label216 v x):
    v x≠0 ∧ ∀t,t≠x→v t=0:=by
  obtain ⟨s,nz,rfl⟩:=h
  exact ⟨by simp [atom215,nz],fun t e=>by simp [atom215,e]⟩

omit [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Mixed216.test {v:Λ→ℂ} {x z:Λ} (h:Mixed216 v x z) (ne:x≠z):
    v x≠0 ∧ ∀t,t≠x→t≠z→v t=0:=by
  rcases h with rfl|rfl <;>
    exact ⟨by simp [atom215,ne],fun t e f=>by simp [atom215,e,f]⟩

omit [Fintype M] [DecidableEq M] [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pivot216 (rows:M→Λ→ℂ) (r:M↪Λ) (heavy:M→Prop)
    (pure:∀i,¬heavy i→Label216 (rows i) (r i))
    (mixed:∀i,heavy i→∃z,Mixed216 (rows i) (r i) z ∧ ∀j,heavy j→ r j≠z):
    Two214 rows r:=by
  have off:∀i j,i≠j→ rows i (r j)≠0→heavy i ∧ ¬heavy j:=by
    intro i j ne nz
    have d:r j≠r i:=fun e=>ne (r.injective e.symm)
    have h:heavy i:=by
      by_contra hn
      exact nz ((pure i hn).test.2 _ d)
    obtain ⟨z,e,apart⟩:=mixed i h
    exact ⟨h,fun hj=>nz ((e.test (apart i h)).2 _ d (apart j hj))⟩
  constructor
  · intro i
    by_cases h:heavy i
    · obtain ⟨_,e,g⟩:=mixed i h
      exact (e.test (g i h)).1
    exact (pure i h).test.1
  intro i j ne nz k d
  by_contra f
  exact (off k i d f).2 (off i j ne nz).1

end
end RectangularH3.U2Jan
end

/- U2Split217 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Friendly217 {M:Type} (rows:M→Λ→ℂ) (r:M↪Λ):Prop:=
  ∀i,Label216 (rows i) (r i) ∨
    ∃z,Mixed216 (rows i) (r i) z ∧ ∀j,r j=z→Label216 (rows j) (r j)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Friendly217.linear {M:Type} [Fintype M] [DecidableEq M] {rows:M→Λ→ℂ} {r:M↪Λ}
    (v:Friendly217 rows r):Free212 rows:=by
  apply Two214.free (p:=r)
  apply pivot216 rows r (fun i=>¬ Label216 (rows i) (r i)) (fun _ h=>not_not.mp h)
  intro i h
  obtain ⟨z,eq,next⟩:=(v i).resolve_left h
  exact ⟨z,eq,fun j hj he=>hj (next j he)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Wires211.finish [Fintype I] [DecidableEq I] [Fintype J]
    (c₀:Wires211 blk nxt A B tag pt p q toG D g e f d d' m w G ord free slots)
    (r:Index212 n P Q s z I↪Λ) (lin:Friendly217 (view212 D idt e f G free) r)
    (size:b=n+K) (fit:c=Nat.card (zset193 blk nxt g)+(m+2))
    (basis:∀i,Reach215 blk D g (idt i))
    (hp:h+1≤P) (hq:h'+1≤Q) (cond:Cond95 P h Q h' K m s z slots):
    Ready204 b c blk nxt A B tag pt p q toG D g:=
  c₀.ready lin.linear size fit basis hp hq cond

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cover217 (u:ι) (e:Fin b↪Λ)
    (tot:∀i,Reach215 blk D (blk u) (e i) ∨ Reach215 blk D (nxt (blk u)) (e i)):
    Covers190 blk nxt D u b:=by
  refine ⟨e,fun i=>?_⟩
  rcases tot i with v|v
  · exact mem_sup_left v
  exact mem_sup_right v

end
end RectangularH3.U2Jan
end

/- U2Split218 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
inductive Slot218 (Λ:Type)
  | base (x:Λ)
  | left (x z:Λ)
  | right (x z:Λ)
deriving DecidableEq

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Slot218.first :Slot218 Λ→Λ
  | .base x | .left x _ | .right x _=>x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Slot218.vec :Slot218 Λ→Λ→ℂ
  | .base x=>atom215 x
  | .left x z=>atom215 x-atom215 z
  | .right x z=>atom215 x+atom215 z

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def At218 (blk:ι→Fin a) (F:ι→Slot218 Λ) (g:Fin a) (u:Λ):Prop:=
  (∃i,blk i=g ∧ F i=.base u) ∨
  (∃i j x z,blk i=g ∧ blk j=g ∧ F i=.left x z ∧ F j=.right x z ∧ (u=x ∨ u=z))

variable {F:ι→Slot218 Λ}

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pair218 {i j:ι} {x z:Λ} (p:F i=.left x z) (q:F j=.right x z):
    Pair215 (Slot218.vec ∘ F) i j x z:=by
  exact ⟨by rw [Function.comp_apply,p];rfl,by rw [Function.comp_apply,q];rfl⟩

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem At218.reach {u:Λ} (v:At218 blk F g u):Reach215 blk (Slot218.vec ∘ F) g u:=by
  rcases v with ⟨i,hi,s⟩|⟨i,j,x,z,hi,hj,p,q,h⟩
  · exact subset_span ⟨i,hi,by rw [Function.comp_apply,s];rfl⟩
  have k:=(pair218 p q).reach hi hj
  rcases h with rfl|rfl
  · exact k.1
  exact k.2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Table218 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (F:ι→Slot218 Λ) (b:ℕ):Prop where
  slots:∀k,blk (p k)=blk (pt k) ∧ tag (p k)=0 ∧ blk (q k)=blk (pt k) ∧ tag (q k)=1
  dest:∀k,tag (pt k)≠2→toG k=out181 tag blk A B (pt k)
  pair:∀k,∃x z,F (p k)=.left x z ∧ F (q k)=.right x z ∧ At218 blk F (nxt (blk (pt k))) x ∧
    (tag (pt k)=2→∀g,g≠toG k→(g=A (blk (pt k)) ∨ g=B (blk (pt k)))→At218 blk F g z)
  cover:∀u,∃e:Fin b↪Λ,∀i,At218 blk F (blk u) (e i) ∨ At218 blk F (nxt (blk u)) (e i)

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Table218.data (v:Table218 blk nxt A B tag pt p q toG F b):
    Diagram185 blk nxt A B tag pt p q toG (Slot218.vec ∘ F) ∧
    ∀u,Covers190 blk nxt (Slot218.vec ∘ F) u b:=by
  refine ⟨diagram215 v.slots v.dest ?_,fun u=>?_⟩
  · intro k
    obtain ⟨x,z,hp,hq,first,last⟩:=v.pair k
    exact ⟨x,z,pair218 hp hq,first.reach,fun h g e a=>(last h g e a).reach⟩
  obtain ⟨e,he⟩:=v.cover u
  exact cover217 u e (fun i=>(he i).imp At218.reach At218.reach)

end
end RectangularH3.U2Jan
end

/- U2Split219 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

variable {F:ι→Slot218 Λ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Agree219 (v:Index212 n P Q s z I↪Λ) (x:Λ):Prop:=
  (∀i,v (.inr (.inl i))≠x) ∧ (∀i,v (.inr (.inr (.inl i)))≠x)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Safe219 (v:Index212 n P Q s z I↪Λ) (slot:Slot218 Λ) (x:Λ):Prop:=
  slot=.base x ∨ ∃z,(slot=.left x z ∨ slot=.right x z) ∧ Agree219 v z

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Locate219 (idt:Fin n↪Λ) (F:ι→Slot218 Λ) (e:Fin P↪ι) (f:Fin Q↪ι)
    (extra:Extra91 s z→Λ) (free:I→ι) (v:Index212 n P Q s z I↪Λ):Prop:=
  (∀i,v (.inl i)=idt i) ∧
  (∀i,Safe219 v (F (e i)) (v (.inr (.inl i)))) ∧
  (∀i,Safe219 v (F (f i)) (v (.inr (.inr (.inl i))))) ∧
  (∀i,v (.inr (.inr (.inr (.inl i))))=extra i) ∧
  (∀i,F (free i)=.base (v (.inr (.inr (.inr (.inr i))))))

omit [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem label219 (x:Λ):Label216 (atom215 x) x:=⟨1,one_ne_zero,(one_smul ℂ _).symm⟩

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem locate219 (v:Index212 n P Q s z I↪Λ) (extra:Extra91 s z→Λ)
    (ok:Locate219 idt F e f extra free v)
    (add:∀i,Label216 (G i) (extra i)):
    Friendly217 (view212 (Slot218.vec ∘ F) idt e f G free) v:=by
  obtain ⟨a,b,c,d,k⟩:=ok
  let rows:=view212 (Slot218.vec ∘ F) idt e f G free
  have base (i:Fin n):Label216 (rows (.inl i)) (v (.inl i)):=by rw [a];exact label219 _
  have star (i:Extra91 s z):Label216 (rows (.inr (.inr (.inr (.inl i))))) (v (.inr (.inr (.inr (.inl i))))) :=by
    rw [d]
    exact add i
  have plain (i:I):Label216 (rows (.inr (.inr (.inr (.inr i))))) (v (.inr (.inr (.inr (.inr i))))) :=by
    change Label216 ((F (free i)).vec) _
    rw [k]
    exact label219 _
  have live (j:Index212 n P Q s z I) (t:ι) (h:rows j=(F t).vec) (u:Safe219 v (F t) (v j)):
      Label216 (rows j) (v j) ∨
      ∃x,Mixed216 (rows j) (v j) x ∧ ∀i,v i=x→Label216 (rows i) (v i):=by
    rw [h]
    rcases u with e|⟨x,s,avoid⟩
    · rw [e]
      exact .inl (label219 _)
    refine .inr ⟨x,?_,?_⟩
    · rcases s with e|e
      · rw [e]
        exact .inl rfl
      rw [e]
      exact .inr rfl
    rintro (i|i|i|i|i) eq
    · exact base i
    · exact (avoid.1 i eq).elim
    · exact (avoid.2 i eq).elim
    · exact star i
    exact plain i
  rintro (i|i|i|i|i)
  · exact .inl (base i)
  · exact live _ _ rfl (b i)
  · exact live _ _ rfl (c i)
  · exact .inl (star i)
  exact .inl (plain i)

end
end RectangularH3.U2Jan
end

/- U2Split220 -/
section
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}
variable {F:ι→Slot218 Λ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Token220 (blk:ι→Fin a) (A B:Fin a→Fin a) (pt p q:κ→ι) (toG:κ→Fin a)
    (tag:ι→Fin 3) (F:ι→Slot218 Λ) (g:Fin a) (u:ι) (y:Λ):Prop:=
  F u=.base y ∨
  ∃k x,toG k=g ∧ pt k=u ∧ (g=A (blk u) ∨ g=B (blk u)) ∧
    tag (p k)=0 ∧ tag (q k)=1 ∧ F (p k)=.left x y ∧ F (q k)=.right x y

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Star220 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (F:ι→Slot218 Λ) (g:Fin a)
    (m:ℕ) (w:Extra91 s z→ι) (extra:Extra91 s z→Λ):Prop where
  star:∀i,tag (w i)=2
  safe:∀i,blk (w i)≠g ∧ nxt (blk (w i))≠g
  agree:∀i j,w i=w j→dir91 m i=dir91 m j
  token:∀i,Token220 blk A B pt p q toG tag F g (w i) (extra i)

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Star220.realize {extra:Extra91 s z→Λ}
    (v:Star220 blk nxt A B tag pt p q toG F g m w extra):
    ∃G:Extra91 s z→Λ→ℂ,Star210 blk nxt A B tag pt p q toG (Slot218.vec ∘ F) g m w G ∧
      ∀i,Label216 (G i) (extra i):=by
  let D:=Slot218.vec ∘ F
  have one (i:Extra91 s z):∃u:Λ→ℂ,Label216 u (extra i) ∧
      (u=D (w i) ∨ ∃k,toG k=g ∧ pt k=w i ∧ (g=A (blk (w i)) ∨ g=B (blk (w i))) ∧
        tag (p k)=0 ∧ tag (q k)=1 ∧ u=D (q k)-D (p k)):=by
    rcases v.token i with plain | ⟨k,x,kt,kp,act,hp,hq,sp,sq⟩
    · exact ⟨_,label219 _,.inl (by unfold D;rw [Function.comp_apply,plain];rfl)⟩
    exact ⟨D (q k)-D (p k),⟨2,by norm_num,(pair218 sp sq).eq.2⟩,.inr ⟨k,kt,kp,act,hp,hq,rfl⟩⟩
  choose G h a using one
  exact ⟨G,⟨v.star,v.safe,v.agree,a⟩,h⟩

end
end RectangularH3.U2Jan
end

/- U2Split221 -/
section
open RectangularH3
open Finset Module Submodule RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] {a K l:Nat}
variable {blk:ι→Fin a} {nxt A B:Fin a→Fin a} {tag:ι→Fin 3} {uo vsc:ι→ℂ}
    {pt p q:κ→ι} {toG:κ→Fin a} {g:Fin a} {C:Matrix ι ι ℂ} {Y:ι→Fin K→ℂ}
    {Z:ι→Fin l→ℂ}
variable {m P h Q h' s z:ℕ} {I J:Type} {Z':ι→Fin (m+2)→ℂ}
variable {Λ:Type} [DecidableEq Λ] [Fintype Λ] {D:ι→Λ→ℂ} {b c n:ℕ}
variable {e:Fin P↪ι} {f:Fin Q↪ι} {d:Fin h↪Fin P} {d':Fin h'↪Fin Q}
    {w:Extra91 s z→ι} {G:Extra91 s z→Λ→ℂ}
    {ord:J↪ι} {idt:Fin n↪Λ} {free:I→ι} {slots:J→Finset I}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Local221 (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (F:ι→Slot218 Λ) (g:Fin a)
    (e:Fin P↪ι) (f:Fin Q↪ι) (d:Fin h↪Fin P) (d':Fin h'↪Fin Q)
    (m:ℕ) (w:Extra91 s z→ι) (extra:Extra91 s z→Λ)
    (ord:J↪ι) (free:I→ι) (slots:J→Finset I):Prop where
  one:Side209 blk nxt A B tag pt p q toG g e d
  two:Side209 blk nxt A B tag pt p q toG g f d'
  diff:∀i j,e i≠f j
  marks:Star220 blk nxt A B tag pt p q toG F g m w extra
  offL:∀i j,ord j≠e i
  offR:∀i j,ord j≠f i
  plain:Separate202 ord tag
  ext:∀j,blk (ord j)≠g ∧ nxt (blk (ord j))≠g
  reach:∀j i,i∈slots j→blk (ord j)=blk (free i) ∧ tag (ord j)=tag (free i)

variable {F:ι→Slot218 Λ} {extra:Extra91 s z→Λ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem Local221.ready [Fintype I] [DecidableEq I] [Fintype J]
    (v:Local221 blk nxt A B tag pt p q toG F g e f d d' m w extra ord free slots)
    (r:Index212 n P Q s z I↪Λ) (lin:Locate219 idt F e f extra free r)
    (size:b=n+K) (fit:c=Nat.card (zset193 blk nxt g)+(m+2))
    (basis:∀i,At218 blk F g (idt i))
    (hp:h+1≤P) (hq:h'+1≤Q) (cond:Cond95 P h Q h' K m s z slots):
    Ready204 b c blk nxt A B tag pt p q toG (Slot218.vec ∘ F) g:=by
  obtain ⟨G,act,add⟩:=v.marks.realize
  have a:Wires211 blk nxt A B tag pt p q toG (Slot218.vec ∘ F) g e f d d' m w G ord free slots:=
    ⟨v.one,v.two,v.diff,act,v.offL,v.offR,v.plain,v.ext,v.reach⟩
  exact a.finish r (locate219 r extra lin add) size fit (fun i=>(basis i).reach) hp hq cond

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Can221 (b c:ℕ) (blk:ι→Fin a) (nxt A B:Fin a→Fin a) (tag:ι→Fin 3)
    (pt p q:κ→ι) (toG:κ→Fin a) (F:ι→Slot218 Λ) (g:Fin a):Prop:=
  ∃(n K m P Q h h' s z N L:ℕ) (idt:Fin n↪Λ) (e:Fin P↪ι) (f:Fin Q↪ι)
    (d:Fin h↪Fin P) (d':Fin h'↪Fin Q) (w:Extra91 s z→ι) (extra:Extra91 s z→Λ)
    (ord:Fin N↪ι) (free:Fin L→ι) (slots:Fin N→Finset (Fin L))
    (r:Index212 n P Q s z (Fin L)↪Λ),
    Local221 blk nxt A B tag pt p q toG F g e f d d' m w extra ord free slots ∧
    Locate219 idt F e f extra free r ∧ b=n+K ∧ c=Nat.card (zset193 blk nxt g)+(m+2) ∧
    (∀i,At218 blk F g (idt i)) ∧ h+1≤P ∧ h'+1≤Q ∧ Cond95 P h Q h' K m s z slots

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem split221 [Fintype κ] {r:ℕ} (cnt:Fintype.card ι=r)
    (ok:Table218 blk nxt A B tag pt p q toG F b)
    (each:∀g,Can221 b c blk nxt A B tag pt p q toG F g):
    GridSpan a b c r:=by
  obtain ⟨d,hf⟩:=ok.data
  refine finish204 cnt d hf fun g=>?_
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,u,lin,sz,fit,vs,hp,hq,cond⟩:=each g
  exact u.ready r lin sz fit vs hp hq cond

end
end RectangularH3.U2Jan
end

/- U2CentralHall -/
section
/- Numerical Hall comparisons after the rank estimates. V24 (73), (85), (86).
   The rank estimates themselves are not hypotheses on an arbitrary U2 input. -/
namespace RectangularH3.U2Jan.CentralHall
variable {K l s z T w v N f q x y d n δ P r b h : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem twoExtras (room : T+s+z ≤ K*l) (le : s≤K) (le' : z≤K) (len : 2≤l) :
    T+s+z ≤ min (min (K*l) T + s + z)
        (min (K+min (K*(l-1)) T+min s z) (2*K+min (K*(l-2)) T)) := by
  have i : K*(l-1)+K=K*l := by
    rw [←Nat.mul_succ, show (l-1).succ=l by omega]
  have j : K*(l-2)+2*K=K*l := by
    rw [Nat.mul_comm 2,←Nat.mul_add,Nat.sub_add_cancel len]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem someGroups (room : T+s+z+δ = K*l) (slots : w ≤ δ+N)
    (cut : w+s+z ≤ v*l) :
    K*l ≤ min (K*l) (v*l+T) + (δ+N-w) := by omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem subcuts (q0 : x ≤ q) (f0 : y ≤ f) (nonempty : 0 < l-q-f)
    (pk : K+3 ≤ P) (gap : 3*q+1+l ≤ P)
    (rate : 2*(P+s) ≤ 5*(l-q-f))
    (strong : 2*(l-q-f) < P+s → K+5 ≤ P) :
    let L := l-x-y
    let Q := q-x
    0 < L ∧ Q+(l-q-f) ≤ L ∧ K+3 ≤ P ∧ 3*Q+1+L ≤ P ∧
    2*(P+s+Q) ≤ 5*L ∧ (2*L < P+s+Q → K+5 ≤ P) := by
  dsimp only
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gain (ds : d ≤ n) (dk : d < K) (bd : b < d)
    (hx : x ≤ q) (hy : y ≤ f) (len : x+y ≤ l)
    (count : h+r=P*n+q*d)
    (total : h+q+f*(b+1)+δ=K*l)
    (room : r+q*(n-d) ≤ δ) :
    h+r+(q-x)*(n-d)+x+y*(b+1) ≤
      K*(x+y)+min ((P+(q-x))*n) (K*(l-(x+y))) := by
  have a1 := Nat.mul_le_mul_left x dk
  have a2 := Nat.mul_le_mul_left y (show b+1 ≤ K by omega)
  rw [Nat.mul_succ,Nat.mul_comm x K] at a1
  rw [Nat.mul_comm y K] at a2
  have a3 := Nat.mul_le_mul_right (b+1) hy
  have a4 := Nat.mul_le_mul_right (n-d) (show q-x≤q by omega)
  have a5 := Nat.mul_le_mul_right d hx
  have a6 : (q-x)*(n-d)+(q-x)*d=(q-x)*n := by
    rw [←Nat.mul_add, Nat.sub_add_cancel ds]
  have a7 : K*(x+y)+K*(l-(x+y))=K*l := by
    rw [←Nat.mul_add, Nat.add_sub_of_le len]
  rw [Nat.mul_add K] at a7 ⊢
  rw [Nat.add_mul]
  rw [Nat.sub_mul q x d] at a6
  omega

/- If an increment is less than the required slope, the same holds
    from then on. No division by the endpoint is needed. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem slope {F : Nat → Nat} (conc : ∀ i, i+2≤s → F i+F (i+2) ≤ 2*F (i+1))
    (bad : F (x+1) < F x+N) (short : F (x+1)<N*(x+1))
    (endpt : N*s ≤ F s) (le : x+1 ≤ s) : False := by
  have prop (j : Nat) (lo : x ≤ j) (hi : j+1 ≤ s) :
      F (j+1)<F j+N ∧ F (j+1)<N*(j+1) := by
    induction j with
    | zero =>
      have z : x=0 := by omega
      subst x
      exact ⟨bad,short⟩
    | succ j ih =>
      by_cases a : x ≤ j
      · obtain ⟨v,w⟩ := ih a (by omega)
        have h := conc j (by omega)
        change F (j+2)<F (j+1)+N ∧ F (j+2)<N*(j+2)
        rw [show j+2=(j+1)+1 from rfl,Nat.mul_succ]
        rw [show j+2=(j+1)+1 from rfl] at h
        omega
      have z : x=j+1 := by omega
      subst x
      exact ⟨bad,short⟩
  have z := (prop (s-1) (by omega) (by omega)).2
  rw [Nat.sub_add_cancel (show 1≤s by omega)] at z
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem concaveCut {F : Nat → Nat} (conc : ∀ i, i+2≤s → F i+F (i+2) ≤ 2*F (i+1))
    (endpt : N*s ≤ F s) (hx : x≤s) : N*x ≤ F x := by
  induction x with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    apply Nat.le_of_not_gt
    intro bad
    apply slope conc _ bad endpt hx
    rw [Nat.mul_succ] at bad
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem hallBound {F : Nat → Nat} (conc : ∀ i, i+2≤s → F i+F (i+2) ≤ 2*F (i+1))
    (full : F s=δ) (need : N*s≤δ) (tail : s≤x → F s≤F x)
    (card : w≤N*x) (total : w≤T) (sup : δ≤T) : w≤F x+(T-δ) := by
  by_cases v : x≤s
  · have h : N*x≤F x := concaveCut conc (by omega) v
    omega
  have h := tail (by omega)
  omega

end RectangularH3.U2Jan.CentralHall
end

/- U2CentralColumns -/
section
namespace RectangularH3.U2Jan.CentralColumns
open CentralPlan CentralHall
variable {T : Table} {a m D z i : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem split (pos : 0<T.d i) (cap : T.C i+z ≤ T.M i*T.d i) :
    T.M i=p T z i+e T z i+q T z i ∧ r T z i<T.d i ∧
    ((e T z i=0 ∧ r T z i=0) ∨ e T z i=1) := by
  have h : q T z i ≤ T.M i := by
    unfold q
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_mul]
    omega
  have r0 : r T z i < T.d i := Nat.mod_lt _ pos
  by_cases v : r T z i=0
  · have e0 : e T z i=0 := by simp [e,v]
    unfold p
    exact ⟨by omega,r0,.inl ⟨e0,v⟩⟩
  have eq := Nat.mod_add_div (T.C i+z) (T.d i)
  change r T z i+T.d i*q T z i=T.C i+z at eq
  have lt : q T z i<T.M i := by
    apply Nat.lt_of_mul_lt_mul_left (a:=T.d i)
    rw [Nat.mul_comm _ (T.M i)]
    omega
  have e1 : e T z i=1 := by simp [e,v]
  unfold p
  exact ⟨by omega,r0,.inr e1⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def askA (T : Table) (z i : Nat) := e T z i*(T.d i+1-r T z i)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def askB (T : Table) (z i : Nat) := e T z i*(r T z i+1)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Supply (T : Table) (a z : Nat) : Prop :=
  ∀ i, i<a → 2 ≤ T.d i ∧ T.C i+z ≤ T.M i*T.d i ∧
    p T z i+e T z i+q T z (T.prev i)+e T z (T.prev i)+T.sigma i ≤ T.N i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lowSupply (h : Shape T a m D) (test : Checks73 T a m D z) : Supply T a z := by
  intro i hi
  let j:=T.prev i
  have hj := h.prev i hi
  obtain ⟨di,ci,all⟩ := test.2.2 i hi
  obtain ⟨dj,cj,_⟩ := test.2.2 j hj
  have b := (all i hi).2.1
  have s := (split (by omega : 0<T.d i) ci).1
  have t := (split (by omega : 0<T.d j) cj).1
  have x := (h.source i hi).2.1
  have y := (h.source j hj).2.1
  dsimp only [j] at *
  exact ⟨di,ci,by omega⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem highSupply (test : ChecksRep T a z) : Supply T a z := by
  intro i hi
  obtain ⟨di,_,_,cap,_,_,need,_⟩ := test i hi
  exact ⟨di,cap,need⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fullCount (h : Shape T a m D) (ok : Supply T a z) (hi : i<a) :
    let j := T.prev i
    let A := askA T z i
    let B := askB T z j
    let n := T.d i+1
    let d := T.d j
    let X := p T z i*n + q T z j*(d+1)
    let left := T.N i-(p T z i+e T z i+q T z j+e T z j)
    X+A+B+delta T z i = T.K i*T.l i ∧ left=delta T z i+T.sigma i ∧
    A ≤ n ∧ B ≤ d ∧
    p T z i*n+(e T z i*n-r T z i)+q T z j*(d+1)+B+left=T.K i*T.l i+T.sigma i := by
  let j := T.prev i
  obtain ⟨di,ci,big⟩ := ok i hi
  obtain ⟨dj,cj,_⟩ := ok j (h.prev i hi)
  obtain ⟨eq,ri,ei⟩ := split (by omega : 0<T.d i) ci
  obtain ⟨_,rj,ej⟩ := split (by omega : 0<T.d j) cj
  have dn : T.N i=delta T z i+(p T z i+e T z i+q T z j+e T z j+T.sigma i) :=
    (Nat.sub_add_cancel big).symm
  have v := count (h.balance i hi) eq (Nat.mod_add_div (T.C i+z) (T.d i))
    (Nat.mod_add_div (T.C j+z) (T.d j)) dn ej
  change T.K i*T.l i+r T z i =
    (p T z i+e T z i)*(T.d i+1)+delta T z i+q T z j*(T.d j+1)+askB T z j at v
  rw [Nat.add_mul] at v
  have a1 : askA T z i + r T z i = e T z i*(T.d i+1) ∧ askA T z i≤T.d i+1 := by
    unfold askA
    rcases ei with ⟨e0,r0⟩|e1
    · simp [e0,r0]
    simp only [e1,Nat.one_mul]
    omega
  have b1 : askB T z j≤T.d j := by
    unfold askB
    rcases ej with ⟨e0,_⟩|e1
    · simp [e0]
    rw [e1,Nat.one_mul]
    omega
  dsimp only [j] at *
  omega

end RectangularH3.U2Jan.CentralColumns
end

/- U2CentralFamily -/
section
namespace RectangularH3.U2Jan.CentralFamily
open RectangularH3.DuetU2 Module Submodule CentralPlan
noncomputable section
variable {K l P Q n d d' v w p0 : ℕ} {T : Table} {a m D i z : ℕ}

/- In the range needed after deleting 0, 1 or 2 third directions,
    the one-group lower bound is the full dimension bound. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem fullA (h : l≤P) (hn : n+3≤l) (x : ℕ) :
    min (P*n) (x*l) ≤ Abound x l P n := by
  have money : P*n ≤ l*(P-3) := by
    have c := Nat.mul_le_mul_left P hn
    rw [Nat.mul_add,Nat.mul_comm P l,Nat.mul_comm P 3] at c
    rw [Nat.mul_sub,Nat.mul_comm l 3]
    omega
  unfold Abound
  split
  · rename_i h0
    rcases h0 with rfl|rfl <;> simp
  split
  · rename_i h1
    rw [min_eq_left h]
    by_cases cut : x≤n
    · rw [min_eq_left cut]
      exact min_le_right _ _
    have hl : P=l := by omega
    rw [min_eq_right (show n≤x by omega),Nat.mul_comm n l,←hl]
    exact min_le_left _ _
  apply le_min (min_le_left _ _)
  have b := Nat.mul_le_mul_left l (show min x (P-3) ≤ max n (min x (P-3)) from le_max_right _ _)
  refine le_trans ?_ b
  by_cases low : x≤P-3
  · rw [min_eq_left low,Nat.mul_comm l x]
    exact min_le_right (P*n) (x*l)
  rw [min_eq_right (show P-3 ≤ x by omega)]
  exact le_trans (min_le_left (P*n) (x*l)) money

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Real (p P K l d : ℕ) : Prop :=
  ∃ (hp : p ≤ P) (s v c : Fin P → ℂ) (Y : Fin P → Fin K → ℂ)
    (Z : Fin P → Fin l → ℂ) (W : Submodule ℂ (Fin p → ℂ)),
    Function.Injective s ∧ finrank ℂ W=d ∧
    min (P*(d+1)) (K*l) ≤ finrank ℂ (span ℂ (family69 hp s v c Y Z W))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem highReal (hp : p0≤P) (hn : d+1≤K) (cut : K+3≤p0) (hl : 0<l) :
    Real p0 P K l d := by
  by_cases easy : P≤l ∨ K≤d+1
  · obtain ⟨s,v,c,Y,Z,W,hs,_,hW,_,hr⟩ := lemma85_first_lower (F:=ℂ)
      (Kd:=K) (l:=l) hp (show d+1≤p0 by omega)
    refine ⟨hp,s,v,c,Y,Z,W,hs,hW,le_trans ?_ hr⟩
    rw [min_eq_right hn]
    by_cases s1 : P≤l
    · rw [min_eq_left s1]
      exact min_le_left _ _
    have same : d+1=K := by omega
    rw [min_eq_right (show l≤P by omega),same,Nat.mul_comm l K]
    exact min_le_right _ _
  have side : min K ((P*(d+1)+l-1)/l)+3 ≤ p0 :=
    le_trans (Nat.add_le_add_right (min_le_left _ _) 3) cut
  exact ⟨hp,lemma85_second hp hl (by omega) (by omega) side⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem highAt (test : ChecksRep T a z) (hi : i<a) (len : 0<l) :
    Real (p T z i) (p T z i+e T z i) (T.K i) l (T.d i) := by
  obtain ⟨_,dk,_,_,bound,_⟩ := test i hi
  have x := bound i hi
  exact highReal (by omega) dk (by omega) len

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Both (P Q v w l d d' : ℕ) : Prop :=
  ∃ (s1 v1 c1 : Fin P → ℂ) (Y1 : Fin P → Fin (v+w) → ℂ) (z1 : Fin P → Fin l → ℂ)
    (W1 : Submodule ℂ (Fin P → ℂ))
    (s2 v2 c2 : Fin Q → ℂ) (Y2 : Fin Q → Fin (v+w) → ℂ) (z2 : Fin Q → Fin l → ℂ)
    (W2 : Submodule ℂ (Fin Q → ℂ)),
    Function.Injective s1 ∧ finrank ℂ W1=d ∧ Function.Injective s2 ∧ finrank ℂ W2=d' ∧
    min (P*(d+1)) (v*l) + min (Q*(d'+1)) (w*l) ≤
      finrank ℂ (span ℂ (family69 (le_refl P) s1 v1 c1 Y1 z1 W1 ∪
        family69 (le_refl Q) s2 v2 c2 Y2 z2 W2))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lowPair (hp : l≤P) (hq : l≤Q) (hi : d+1+3≤l) (hj : d'+1+3≤l) (v w : ℕ) :
    Both P Q v w l d d' := by
  obtain ⟨s1,v1,c1,Y1,z1,W1,s2,v2,c2,Y2,z2,W2,h1,h2,h3,h4,lower⟩ :=
    jsplit_realized (v:=v) (w:=w) (l:=l) (show d+1≤P by omega) (show d'+1≤Q by omega)
  exact ⟨s1,v1,c1,Y1,z1,W1,s2,v2,c2,Y2,z2,W2,h1,h2,h3,h4,
    le_trans (Nat.add_le_add (fullA hp hi v) (fullA hq hj w)) lower⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem lowAt (h : Shape T a m D) (test : Checks73 T a m D z) (hi : i<a)
    (len : l ≤ T.l i) (del : T.l i ≤ l+2) (v w : ℕ) :
    Both (p T z i) (q T z (T.prev i)) v w l (T.d i) (T.d (T.prev i)) := by
  obtain ⟨di,_,u⟩ := (test.2.2 i hi).2.2 i hi
  obtain ⟨dj,_,t⟩ := (test.2.2 _ (h.prev i hi)).2.2 i hi
  have hp := (u _ (.inl rfl)).1
  have hq := (t _ (.inr rfl)).1
  exact lowPair (le_trans len hp) (le_trans len hq) (by omega) (by omega) v w

end
end RectangularH3.U2Jan.CentralFamily
end

/- U2CentralDirect -/
section
/- Direct sums suffice in the small-ratio region, even after up to two
   third-coordinate deletions and in every nonempty ordinary-group test.
   No joint interpolation on a shared second direction is needed here. -/
namespace RectangularH3.U2Jan.CentralDirect
open CentralPlan CentralColumns CentralBalance CentralCycle CentralTransfer CentralRate
variable {A B K l T s z δ L m D a b t i : Nat}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Enough (A B K l target : Nat) : Prop :=
  ∃ v w, v+w=K ∧ target ≤ min A (v*l) + min B (w*l)

/- Use the floor of A/l, or the next integer. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem spare (pos : 0<l) (count : T≤A+B) (room : T+l≤K*l) :
    Enough A B K l T := by
  by_cases big : K*l ≤ A
  · exact ⟨K,0,by omega,by omega⟩
  let v := A/l
  have lt : v<K := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have right : A < (v+1)*l := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self v)
  have left : v*l ≤ A := Nat.div_mul_le_self A l
  have sum : (K-(v+1))*l+(v+1)*l=K*l := by rw [←Nat.add_mul,Nat.sub_add_cancel lt]
  rw [Nat.succ_mul] at right sum
  exact ⟨v+1,K-(v+1),by omega,by rw [Nat.succ_mul];omega⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem full (pos : 0<l) (room : K*l+l≤A+B) : Enough A B K l (K*l) := by
  by_cases big : K*l ≤ A
  · exact ⟨K,0,by omega,by omega⟩
  let v := A/l
  have lt : v<K := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have right : A < (v+1)*l := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self v)
  have left : v*l ≤ A := Nat.div_mul_le_self A l
  have sum : (K-v)*l+v*l=K*l := by rw [←Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt lt)]
  rw [Nat.succ_mul] at right
  exact ⟨v,K-v,by omega,by omega⟩

/- Three projected ranks sufficient for two extra evaluation points. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Three (A B s z K l : Nat) : Prop :=
  Enough A B K l (A+B) ∧
  Enough A B K (l-1) (A+B+max s z-K) ∧
  Enough A B K (l-2) (A+B+s+z-2*K)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem three (len : 3≤l) (size : s≤K) (size' : z≤K)
    (room : A+B+s+z+l ≤ K*l) : Three A B s z K l := by
  have id1 : K*(l-1)+K=K*l := by rw [←Nat.mul_succ,show (l-1).succ=l by omega]
  have id2 : K*(l-2)+2*K=K*l := by
    rw [Nat.mul_comm 2,←Nat.mul_add,Nat.sub_add_cancel (by omega : 2≤l)]
  have k : 1 ≤ K := by
    by_cases bad : K=0
    · rw [bad,Nat.zero_mul] at room
      omega
    omega
  have e1 := Nat.mul_le_mul_right (l-1) k
  have e2 := Nat.mul_le_mul_right (l-2) k
  rw [Nat.one_mul] at e1 e2
  exact ⟨spare (by omega) (by omega) (by omega),
    spare (by omega) (by omega) (by omega),spare (by omega) (by omega) (by omega)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ordinary (len : 260≤l) (hm : 1000 ≤ m) (h : 100*l ≤ 45*m)
    (eq : A+B+s+z+δ=K*l) (sum : s+z≤m) (top : δ ≤ 6*(m+1))
    (v : Nat) (hv : 16*m ≤ 100*v) :
    Enough A B (K-v) l ((K-v)*l) := by
  by_cases large : K≤v
  · rw [Nat.sub_eq_zero_of_le large,Nat.zero_mul]
    exact ⟨0,0,rfl,Nat.zero_le _⟩
  have step := Nat.mul_le_mul_left v len
  rw [Nat.mul_comm v 260] at step
  have kl : (K-v)*l+v*l=K*l := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : v≤K)]
  exact full (by omega) (by omega)

variable {R : Table}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def basic (R : Table) (u i : Nat) := p R u i*(R.d i+1)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def other (R : Table) (u i : Nat) := q R u (R.prev i)*(R.d (R.prev i)+1)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Direct (R : Table) (a u : Nat) : Prop :=
  ∀ i, i<a →
    Three (basic R u i) (other R u i) (askA R u i) (askB R u (R.prev i)) (R.K i) (R.l i) ∧
    ∀ j, j<a → ∀ y, y=p R u j ∨ y=q R u j → ∀ v, y-R.d j ≤ v →
      Enough (basic R u i) (other R u i) (R.K i-v) (R.l i) ((R.K i-v)*R.l i)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem direct (h : Low R a m D) (hn : ∀ i, i<a → R.N i ≤ 6*(m+1)) :
    Direct R a (D*(m/2)) := by
  let u := D*(m/2)
  have test : Checks73 R a m D u := lowPlan h
  obtain ⟨hm,hd,dm⟩ := h.width
  have sd (i : Nat) (hi : i<a) : Good m (q R u i) ∧ Good m (p R u i) := by
    obtain ⟨ms,mt,ds,dt⟩ := h.source i hi
    obtain ⟨b,c,_,_⟩ := sides hm hd ds dt ms mt (h.shifts i hi)
    exact ⟨b,c⟩
  intro i hi
  have hj := h.prev i hi
  have psize := (sd i hi).2.2
  have qsize := (sd _ hj).1.2
  have dep := (h.source i hi).2.2.2
  have dep' := (h.source _ hj).2.2.2
  obtain ⟨k,l,L0,n⟩ := h.size i hi
  obtain ⟨count,_,s,z,_⟩ := fullCount h.toShape (lowSupply h.toShape test) hi
  change basic R u i + other R u i + askA R u i + askB R u (R.prev i) + delta R u i =
    R.K i*R.l i at count
  have ef (i : Nat) : e R u i ≤ 1 := by unfold e;split <;> omega
  have d0 : R.l i ≤ delta R u i := by
    have e1 := ef i
    have e2 := ef (R.prev i)
    unfold delta
    omega
  have d1 : delta R u i ≤ 6*(m+1) := Nat.le_trans (Nat.sub_le _ _) (hn i hi)
  refine ⟨three (A:=basic R u i) (B:=other R u i) (s:=askA R u i) (z:=askB R u (R.prev i)) (by omega) (by omega) (by omega) (Nat.le_trans (Nat.add_le_add_left d0 _) (Nat.le_of_eq count)),?_⟩
  intro j h' y hy v hv
  have sz : 47*m ≤ 100*y := by
    rcases hy with rfl|rfl
    · exact (sd j h').2.1
    exact (sd j h').1.1
  have dj := (h.source j h').2.2.2
  exact ordinary (by omega) hm l count (by omega) d1 v (by omega)

/- Specialization to the three actual box parameters outside shortTable. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem actualDirect (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (ht : 5≤t)
    (upper : t+6≤a+b-2) (active : 19226≤b → b<4*t+540)
    (frac : 100*t≤43*b)
    (outside : ¬ (b≤19225 ∧ t<610 ∧ 2*mass a b t-b<260)) :
    let T := instanceTable a b t
    let m := mass a b t
    let D := 2*m-b
    Shape T a m D ∧ Checks73 T a m D (D*(m/2)) ∧ Direct T a (D*(m/2)) := by
  let L := a+b-2
  let c := L+t
  let r := (a*b*c+(2*L+t-1))/(2*L+t)
  let m := r/a
  let D := 2*m-b
  let s := r*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := rfl
  have rt : t≤b := by omega
  have rr : r=(a*b*c+(L+c-1))/(L+c) := by
    rw [show L+c=2*L+t by omega]
  obtain ⟨deficit,bd,ss⟩ := CentralRounding.rounded lo hb hl rr rfl (show s=_ from rfl)
  obtain ⟨pos,_,_,dt⟩ := removeFloors lo hb hl up ht rt rfl (show m=_ from rfl)
  have dl : b+D=2*m := by unfold D;omega
  have hh : Params a b c t r s m D :=
    ⟨lo,up,hb,rfl,dl,by omega,rt,dt,ss,by omega,deficit,by unfold L at *;omega⟩
  have h : Raw (instanceTable a b t) a b t m D := raw hh
  have win : (b ≤ 19225 ∧ t < 610 ∧ D < 260) ∨ (260 ≤ D ∧ 2*D+7 ≤ t) :=
    window lo up hb ht rt active
  have ge : 260 ≤ D ∧ 2*D+7 ≤ t := win.resolve_left outside
  have bounds : 1000 ≤ m ∧ 1000*(D+2) ≤ 304*m ∧ 69*m ≤ 100*(b-m-1) ∧
      100*(t-D+6) ≤ 45*m := smallSide lo up hb ht frac
  obtain ⟨hm,cap,bK,bl⟩ := bounds
  have small : Low (instanceTable a b t) a m D := by
    refine ⟨h.toShape,⟨hm,ge.1,cap⟩,?_,?_⟩
    · exact fun i hi => CentralWidth.low hm pos frac (h.width i hi)
    intro i hi
    obtain ⟨k,_,ll,lh,n,_,q⟩ := h.bounds i hi
    have u := Nat.mul_le_mul_right m (show 3 ≤ a-2 by omega)
    omega
  refine ⟨h.toShape,lowPlan small,direct small ?_⟩
  intro i hi
  exact Nat.le_trans (h.bounds i hi).2.2.2.2.2.1
    (Nat.mul_le_mul_right (m+1) (show a-2≤6 by omega))

end RectangularH3.U2Jan.CentralDirect
end

/- U2CentralRealized -/
section
namespace RectangularH3.U2Jan.CentralRealized
open CentralPlan CentralColumns CentralCycle CentralDirect CentralRate CentralFamily
open RectangularH3.DuetU2 Submodule Module
noncomputable section

variable {a b m D t i u l x target : ℕ} {R : Table}

/- The actual two families in the common complex ambient space of size x by l. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def PairRank (R : Table) (u i x l target : ℕ) : Prop :=
  let P := p R u i
  let Q := q R u (R.prev i)
  ∃ (s1 v1 c1 : Fin P → ℂ) (Y1 : Fin P → Fin x → ℂ) (z1 : Fin P → Fin l → ℂ)
    (W1 : Submodule ℂ (Fin P → ℂ))
    (s2 v2 c2 : Fin Q → ℂ) (Y2 : Fin Q → Fin x → ℂ) (z2 : Fin Q → Fin l → ℂ)
    (W2 : Submodule ℂ (Fin Q → ℂ)),
    Function.Injective s1 ∧ finrank ℂ W1=R.d i ∧
    Function.Injective s2 ∧ finrank ℂ W2=R.d (R.prev i) ∧
    target ≤ finrank ℂ (span ℂ (family69 (le_refl P) s1 v1 c1 Y1 z1 W1 ∪
        family69 (le_refl Q) s2 v2 c2 Y2 z2 W2))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pairRank (h : Shape R a m D) (test : Checks73 R a m D u) (hi : i<a)
    (len : l ≤ R.l i) (del : R.l i ≤ l+2)
    (room : Enough (basic R u i) (other R u i) x l target) :
    PairRank R u i x l target := by
  obtain ⟨v,w,rfl,bd⟩ := room
  obtain ⟨s1,v1,c1,Y1,z1,W1,s2,v2,c2,Y2,z2,W2,h1,h2,h3,h4,h5⟩ :=
    lowAt h test hi len del v w
  exact ⟨s1,v1,c1,Y1,z1,W1,s2,v2,c2,Y2,z2,W2,h1,h2,h3,h4,le_trans bd h5⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def PairTests (R : Table) (a u : ℕ) : Prop :=
  ∀ i, i<a →
    let T := basic R u i + other R u i
    let s := askA R u i
    let z := askB R u (R.prev i)
    let K := R.K i
    let L := R.l i
    PairRank R u i K L T ∧
    PairRank R u i K (L-1) (T+max s z-K) ∧
    PairRank R u i K (L-2) (T+s+z-2*K) ∧
    ∀ j, j<a → ∀ y, y=p R u j ∨ y=q R u j → ∀ v, y-R.d j ≤ v →
      PairRank R u i (K-v) L ((K-v)*L)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem smallCases (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (ht : 5≤t)
    (upper : t+6≤a+b-2) (active : 19226≤b → b<4*t+540)
    (frac : 100*t≤43*b)
    (outside : ¬ (b≤19225 ∧ t<610 ∧ 2*mass a b t-b<260)) :
    let T := instanceTable a b t
    let m := mass a b t
    let D := 2*m-b
    PairTests T a (D*(m/2)) := by
  obtain ⟨h,test,direct⟩ := actualDirect lo up hb ht upper active frac outside
  dsimp only
  intro i hi
  obtain ⟨⟨h0,h1,h2⟩,hl⟩ := direct i hi
  exact ⟨pairRank h test hi (Nat.le_refl _) (by omega) h0,
    pairRank h test hi (Nat.sub_le _ 1) (by omega) h1,
    pairRank h test hi (Nat.sub_le _ 2) (by omega) h2,
    fun j hj y hy v hv => pairRank h test hi (Nat.le_refl _) (by omega) (hl j hj y hy v hv)⟩

/- Case I in (85): project away all the incoming second-group third vectors. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem highI (test : ChecksRep R a u) (hi : i<a)
    (fit : (p R u i+e R u i)*(R.d i+1) ≤
      R.K i*(R.l i-q R u (R.prev i)-e R u (R.prev i))) :
    let P := p R u i+e R u i
    let U := R.l i-q R u (R.prev i)-e R u (R.prev i)
    ∃ (hp : p R u i ≤ P) (s v c : Fin P → ℂ) (Y : Fin P → Fin (R.K i) → ℂ)
      (Z : Fin P → Fin U → ℂ) (W : Submodule ℂ (Fin (p R u i) → ℂ)),
      Function.Injective s ∧ finrank ℂ W=R.d i ∧
      P*(R.d i+1) ≤ finrank ℂ (span ℂ (family69 hp s v c Y Z W)) := by
  obtain ⟨_,_,_,_,_,_,_,gate,_⟩ := test i hi
  have pos : 0<R.l i-q R u (R.prev i)-e R u (R.prev i) := gate.1
  obtain ⟨hp,s,v,c,Y,Z,W,hs,hw,hb⟩ := highAt test hi pos
  rw [min_eq_left fit] at hb
  exact ⟨hp,s,v,c,Y,Z,W,hs,hw,hb⟩

/- Basic points alone fill the quotient of the receiver by v second
    directions, including the case where x=K-v is smaller than d+1. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem highFill (test : ChecksRep R a u) (hi : i<a)
    (xs : x ≤ R.K i) (len : R.l i ≤ p R u i)
    (fit : x * R.l i ≤ p R u i * (R.d i+1)) :
    let P := p R u i
    ∃ (s v c : Fin P → ℂ) (Y : Fin P → Fin x → ℂ)
      (Z : Fin P → Fin (R.l i) → ℂ) (W : Submodule ℂ (Fin P → ℂ)),
      Function.Injective s ∧ finrank ℂ W=R.d i ∧
      x * R.l i ≤ finrank ℂ (span ℂ (family69 (le_refl P) s v c Y Z W)) := by
  obtain ⟨_,k,_,_,bound,_,_,gate,_⟩ := test i hi
  have bnd := bound i hi
  have pos : 0<R.l i-q R u (R.prev i)-e R u (R.prev i) := gate.1
  by_cases low : x ≤ R.d i+1
  · obtain ⟨s,v,c,Y,Z,W,hs,_,hw,_,hr⟩ :=
      lemma85_first_lower (F:=ℂ) (Kd:=x) (l:=R.l i) (le_refl (p R u i))
        (show R.d i+1 ≤ p R u i by omega)
    rw [min_eq_right len,min_eq_left low,Nat.mul_comm (R.l i) x] at hr
    exact ⟨s,v,c,Y,Z,W,hs,hw,hr⟩
  obtain ⟨_,s,v,c,Y,Z,W,hs,hw,hr⟩ :=
    highReal (le_refl (p R u i)) (show R.d i+1 ≤ x by omega) (by omega)
      (show 0<R.l i by omega)
  rw [min_eq_right fit] at hr
  exact ⟨s,v,c,Y,Z,W,hs,hw,hr⟩

end
end RectangularH3.U2Jan.CentralRealized
end

/- U2LowJ -/
section
namespace RectangularH3.U2Jan.LowPair
open CentralPlan CentralDirect CentralCycle CentralColumns Pack77
variable {T : Table} {a m D u i P d Q e x l n : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem product (h : l≤P) (g : d+4≤l) : P*(d+1)≤(P-3)*l := by
  have pay := Nat.mul_le_mul_left P (show d+1+3≤l by omega)
  rw [Nat.mul_add,Nat.mul_comm P 3] at pay
  rw [Nat.sub_mul]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem J (p : l≤P) (q : l≤Q) (lp : d+4≤l) (lq : e+4≤l)
    (h : Enough (P*(d+1)) (Q*(e+1)) x l n) : n ≤ J87 P d Q e x l := by
  have ok := And.intro p (And.intro q (And.intro (product p lp) (product q lq)))
  unfold J87
  rw [if_pos ok]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨v,w,rfl,hv⟩ := h
  rw [Nat.add_mul]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Bounds (T : Table) (u i : ℕ) : Prop where
  fst : T.d i+1≤p T u i
  snd : T.d (T.prev i)+1≤q T u (T.prev i)
  length : 2≤T.l i
  apply : ∀ (x l n : ℕ), l≤T.l i → T.l i≤l+2 →
    Enough (basic T u i) (other T u i) x l n →
    n≤J87 (p T u i) (T.d i) (q T u (T.prev i)) (T.d (T.prev i)) x l

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem bounds (h : Shape T a m D) (test : Checks73 T a m D u) (hi : i<a) :
    Bounds T u i := by
  let j := T.prev i
  have hj := h.prev i hi
  obtain ⟨w,_,r⟩ := (test.2.2 i hi).2.2 i hi
  obtain ⟨w',_,r'⟩ := (test.2.2 j hj).2.2 i hi
  have p0 := (r _ (.inl rfl)).1
  have q0 := (r' _ (.inr rfl)).1
  refine ⟨by omega,show T.d j+1≤q T u j by omega,by omega,?_⟩
  intro x l n lo up g
  exact J (lo.trans p0) (lo.trans q0) (by omega) (show T.d j+4≤l by omega) g
end RectangularH3.U2Jan.LowPair
end

/- U2Split222 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan
noncomputable section
open Pack77
variable {P Q K l d e x m s : ℕ} {I J:Type}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rank222 (hp:l≤P) (hq:l≤Q) (hd:d+4≤l) (he:e+4≤l) (K:ℕ):
    min (K*l) (P*(d+1)+Q*(e+1))≤J87 P d Q e K l:=by
  have h:=LowPair.product hp hd
  have j:=LowPair.product hq he
  unfold J87
  rw [if_pos ⟨hp,hq,h,j⟩]
  exact le_max_of_le_right (le_max_right _ _)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem bonus222 (hp:m+2≤P) (hq:m+2≤Q) (hd:d+5≤m+2) (he:e+5≤m+2)
    (hs:s≤K):
    min (K*(m+2)) (P*(d+1)+Q*(e+1)+s)≤gain91 P d Q e K (m+2) s 0:=by
  have u:=rank222 hp hq (d:=d) (e:=e) (by omega) (by omega) K
  have v:=rank222 (l:=m+2-1) (P:=P) (Q:=Q) (d:=d) (e:=e)
    (by omega) (by omega) (by omega) (by omega) K
  have w:K*(m+2)=K*(m+2-1)+K:=by rw [show m+2-1=m+1 by omega,Nat.mul_succ K (m+1)]
  unfold gain91 cap91
  split_ifs <;> omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ample222 [DecidableEq I] [Fintype J] (slots:J→Finset I)
    (hp:m+2≤P) (hq:m+2≤Q) (hd:d+5≤m+2) (he:e+5≤m+2)
    (hs:s≤K) (vol:K*(m+2)≤P*(d+1)+Q*(e+1)+s+Fintype.card J)
    (space:∀j,Fintype.card J+s≤(slots j).card*(m+2)):
    Cond95 P d Q e K m s 0 slots:=by
  intro T
  by_cases zero:T=∅
  · have u:=bonus222 hp hq hd he hs
    have h:used95 slots T=∅:=by simp [zero,used95]
    rw [h,card_empty,Nat.sub_zero,zero,card_empty,Nat.sub_zero,H91]
    omega
  obtain ⟨j,hj⟩:=Finset.nonempty_iff_ne_empty.mpr zero
  have u:(slots j).card≤(used95 slots T).card:=Finset.card_le_card
    (fun i hi=>Finset.mem_biUnion.mpr ⟨j,hj,hi⟩)
  have v:=Nat.mul_le_mul_right (m+2) u
  have w:=space j
  have t:=rank222 hp hq (d:=d) (e:=e) (by omega) (by omega) (K-(used95 slots T).card)
  have f:(K-(used95 slots T).card)*(m+2)≤P*(d+1)+Q*(e+1):=by
    rw [Nat.sub_mul]
    omega
  rw [min_eq_left f] at t
  unfold H91 gain91
  omega

end
end RectangularH3.U2Jan
end

/- U2Split223 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def A (i:Fin a):Fin a:=next59 (next59 i)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def B (i:Fin a):Fin a:=next59 (A i)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def sel (a:ℕ):Fin 3:=if a=5 then 1 else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def send (i:Fin a) (t:Fin 3):Fin a:=if t=1 then B i else A i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def route223 (a:ℕ):Prop:=∀i:Fin a,
  A i≠i ∧ A i≠next59 i ∧ B i≠i ∧ B i≠next59 i ∧ B i≠A i ∧
  next59 (A i)≠i ∧ next59 (B i)≠i ∧ next59 (next59 i)≠i ∧
  send (next59 i) 1≠i ∧ send (next59 i) 1≠A i ∧ send (next59 i) 1≠B i ∧
  send (A i) 0≠i ∧ send (A i) 0≠A i ∧ send (A i) 0≠B i ∧
  send (B i) (sel a)≠i ∧ send (B i) (sel a)≠A i ∧ send (B i) (sel a)≠B i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
instance (a:ℕ):Decidable (route223 a):=by unfold route223;infer_instance
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem routes (lo:5≤a) (hi:a≤8):route223 a:=by
  have h:a=5 ∨ a=6 ∨ a=7 ∨ a=8:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Plan (a:ℕ) where
  lo:5≤a
  hi:a≤8
  D:ℕ
  n:Fin a→Fin 3→ℕ
  h:Fin a→ℕ
  v:Fin a→ℕ
  one:∀i,n i 2=1
  plenty:∀i t,t≠2→3*D≤n i t
  first:∀i,v i≤h i
  last:∀i,h i≤D

namespace Plan
variable (u:Plan a)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Point:=Σ i:Fin a,Σ t:Fin 3,Fin (u.n i t)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Link:=Σ i:Fin a,Fin (u.h i) × Bool
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Event:=Σ x:u.Point,Fin (u.h x.1)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def blk (x:u.Point):Fin a:=x.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tag (x:u.Point):Fin 3:=x.2.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def num (x:u.Point):ℕ:=x.2.2.val
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def atPos (i:Fin a) (t:Fin 3):Fin (u.n i t)↪u.Point:=
  ⟨fun j=>⟨i,t,j⟩,by intro j k eq;simpa using eq⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def start (i:Fin a) (t:Fin 3) (ht:t≠2):Fin (u.h i)↪Fin (u.n i t):=
  Fin.castLEEmb (by have:=u.last i;have:=u.plenty i t ht;omega)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def L (i:Fin a) (j:Fin (u.h i)):u.Point:=u.atPos i 0 (u.start i 0 (by decide) j)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def R (i:Fin a) (j:Fin (u.h i)):u.Point:=u.atPos i 1 (u.start i 1 (by decide) j)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def star (i:Fin a):u.Point:=u.atPos i 2 ⟨0,by rw [u.one];decide⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem extP {x y:u.Point} (i:u.blk x=u.blk y) (t:u.tag x=u.tag y) (v:u.num x=u.num y):x=y:=by
  rcases x with ⟨k,t₁,j⟩
  rcases y with ⟨k',t₂,j'⟩
  change k=k' at i
  change t₁=t₂ at t
  subst k' t₂
  rw [show j=j' from Fin.ext v]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def head: u.Link→u.Point
  | ⟨i,j,false⟩=>u.L i j
  | ⟨i,j,true⟩=>u.R i j
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pick (i:Fin a) (j:Fin (u.h i)):Fin a:=if j.val<u.v i then B i else A i
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def place (i:Fin a) (t:Fin 3) (ht:t≠2) (k:ℕ) (hk:k<2*u.D):u.Point:=
  u.atPos i t ⟨u.D+k,by have:=u.plenty i t ht;omega⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tail: u.Link→u.Point
  | ⟨i,j,false⟩=>u.place (next59 i) 1 (by decide) j.val (by have:=u.last i;omega)
  | ⟨i,j,true⟩=>if j.val<u.v i then u.place (A i) 0 (by decide) j.val (by have:=u.last i;omega)
    else u.place (B i) (sel a) (by unfold sel;split<;>decide) (u.D+j.val) (by have:=u.last i;omega)

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split224 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem bpos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.blk (u.atPos i t j)=i:=rfl
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem tpos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.tag (u.atPos i t j)=t:=rfl
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem npos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.num (u.atPos i t j)=j.val:=rfl
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem sta (i:Fin a) (t:Fin 3) (h:t≠2) (j:Fin (u.h i)):
    (u.start i t h j).val=j.val:=rfl
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem shape (x:u.Link):u.blk (u.head x)=x.1 ∧ u.num (u.head x)=x.2.1.val ∧
    u.tag (u.head x)=(if x.2.2 then 1 else 0) ∧
    u.D≤u.num (u.tail x) ∧ u.num (u.tail x)<3*u.D ∧ u.tag (u.tail x)≠2:=by
  rcases x with ⟨i,j,_|_⟩ <;>have :=u.last i
  · exact ⟨rfl,rfl,rfl,show u.D≤u.D+j.val by omega,show u.D+j.val<3*u.D by omega,by exact (by decide : (1:Fin 3)≠2)⟩
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [tail]
  split
  · exact ⟨show u.D≤u.D+j.val by omega,show u.D+j.val<3*u.D by omega,by exact (by decide : (0:Fin 3)≠2)⟩
  exact ⟨show u.D≤u.D+(u.D+j.val) by omega,show u.D+(u.D+j.val)<3*u.D by omega,
    show sel a≠2 by unfold sel;split<;>decide⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem hinj:Function.Injective u.head:=by
  rintro ⟨i,j,t⟩ ⟨k,l,s⟩ eq
  have a:=congrArg u.blk eq
  rw [(u.shape _).1,(u.shape _).1] at a
  change i=k at a
  subst k
  have h:=congrArg u.num eq
  rw [(u.shape _).2.1,(u.shape _).2.1] at h
  have e:j=l:=Fin.ext h
  subst l
  have y:=congrArg u.tag eq
  rw [(u.shape _).2.2.1,(u.shape _).2.2.1] at y
  cases t <;>cases s <;> first|rfl|exact ((by decide : (0:Fin 3)≠1) y).elim|exact ((by decide : (1:Fin 3)≠0) y).elim

include u in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem back (i:Fin a):prev59 (next59 i)=i:=(cycle59 (by have:=u.lo;omega) i).1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def source (a:ℕ) (x:Fin a) (t:Fin 3) (n D:ℕ):Fin a:=
  if 2*D≤n then prev59 (prev59 (prev59 x)) else
  if t=1 then prev59 x else prev59 (prev59 x)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem recover (x:u.Link):
    source a (u.blk (u.tail x)) (u.tag (u.tail x)) (u.num (u.tail x)) u.D=x.1 ∧
    (if 2*u.D≤u.num (u.tail x) then u.num (u.tail x)-2*u.D else u.num (u.tail x)-u.D)=x.2.1.val ∧
    (decide (2*u.D≤u.num (u.tail x) ∨ u.tag (u.tail x)≠1))=x.2.2:=by
  rcases x with ⟨i,j,_|_⟩ <;>have :=u.last i
  · simp [source,tail,place,show ¬2*u.D≤u.D+j.val by omega,u.back]
  simp only [tail]
  split
  · change source a (A i) 0 (u.D+j.val) u.D=i ∧
      (if 2*u.D≤u.D+j.val then u.D+j.val-2*u.D else u.D+j.val-u.D)=j.val ∧
      (decide (2*u.D≤u.D+j.val ∨ (0:Fin 3)≠1))=true
    simp [source,A,show ¬2*u.D≤u.D+j.val by omega,u.back]
  change source a (B i) (sel a) (u.D+(u.D+j.val)) u.D=i ∧
    (if 2*u.D≤u.D+(u.D+j.val) then u.D+(u.D+j.val)-2*u.D else u.D+(u.D+j.val)-u.D)=j.val ∧
    (decide (2*u.D≤u.D+(u.D+j.val) ∨ sel a≠1))=true
  simp [source,B,A,show 2*u.D≤u.D+(u.D+j.val) by omega,u.back]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tinj:Function.Injective u.tail:=by
  rintro ⟨i,j,t⟩ ⟨k,l,s⟩ eq
  have h:=u.recover ⟨i,j,t⟩
  rw [eq] at h
  have a:=u.recover ⟨k,l,s⟩
  have b:k=i:=a.1.symm.trans h.1
  subst k
  have c:l=j:=Fin.ext (a.2.1.symm.trans h.2.1)
  have d:s=t:=a.2.2.symm.trans h.2.2
  subst s l
  rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem apart (x y:u.Link):u.head x≠u.tail y:=by
  intro e
  have h:=(u.shape x).2.1
  rw [e] at h
  have:=u.last x.1
  have:=(u.shape y).2.2.2.1
  omega
end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split225 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def label (p:u.Point):u.Point:=
  if h:∃x,u.tail x=p then u.head h.choose else p

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem copy (x:u.Link):u.label (u.tail x)=u.head x:=by
  have h:∃y,u.tail y=u.tail x:=⟨x,rfl⟩
  rw [label,dif_pos h,u.tinj h.choose_spec]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem keep (x:u.Link):u.label (u.head x)=u.head x:=by
  rw [label,dif_neg]
  exact fun ⟨y,e⟩=>u.apart x y e.symm

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem unique (S:u.Point→Prop) (no:∀x,S (u.head x)→S (u.tail x)→False)
    {p q:u.Point} (hp:S p) (hq:S q) (he:u.label p=u.label q):p=q:=by
  unfold label at he
  split at he
  · rename_i h
    split at he
    · rename_i k
      exact h.choose_spec.symm.trans ((congrArg u.tail (u.hinj he)).trans k.choose_spec)
    exact (no _ (he.symm ▸ hq) (h.choose_spec.symm ▸ hp)).elim
  split at he
  · rename_i h
    exact (no _ (he ▸ hp) (h.choose_spec.symm ▸ hq)).elim
  exact he

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def frame (p:u.Point):Slot218 u.Point:=
  if h:∃x,u.head x=p then
    let i:=h.choose.1
    let j:=h.choose.2.1
    if h.choose.2.2 then .right (u.L i j) (u.R i j) else .left (u.L i j) (u.R i j)
  else .base (u.label p)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pair (i:Fin a) (j:Fin (u.h i)):
    u.frame (u.L i j)=.left (u.L i j) (u.R i j) ∧
    u.frame (u.R i j)=.right (u.L i j) (u.R i j):=by
  have aux (b:Bool):
      u.frame (u.head ⟨i,j,b⟩)=
      if b then .right (u.L i j) (u.R i j) else .left (u.L i j) (u.R i j):=by
    have h:∃x,u.head x=u.head ⟨i,j,b⟩:=⟨_,rfl⟩
    rw [frame,dif_pos h,u.hinj h.choose_spec]
  exact ⟨aux false,aux true⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem incoming (x:u.Link):u.frame (u.tail x)=.base (u.head x):=by
  rw [frame,dif_neg,u.copy]
  exact fun ⟨y,e⟩=>u.apart y x e

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem own (p:u.Point):At218 u.blk u.frame (u.blk p) (u.label p):=by
  by_cases h:∃x,u.head x=p
  · obtain ⟨x,rfl⟩:=h
    rw [u.keep,(u.shape x).1]
    rcases x with ⟨i,j,_|_⟩ <;>
      exact .inr ⟨u.L i j,u.R i j,_,_,rfl,rfl,(u.pair i j).1,(u.pair i j).2,by first | exact .inl rfl | exact .inr rfl⟩
  exact .inl ⟨p,rfl,by rw [frame,dif_neg h]⟩
end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split226 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Row (i:Fin a):=Σ t:Fin 3,Fin (u.n i t)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def M (i:Fin a):ℕ:=u.n i 0+u.n i 1+1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem row (i:Fin a):Fintype.card (u.Row i)=u.M i:=by
  simp only [Row,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_succ]
  change u.n i 0+(u.n i 1+(u.n i 2+0))=_
  rw [u.one,M];omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem total:Fintype.card u.Point=∑i,u.M i:=by
  change Fintype.card (Σi,u.Row i)=_
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _=>u.row i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem adj (g:Fin a):Fintype.card {x:u.Point//u.blk x=g ∨ u.blk x=next59 g}=
    u.M g+u.M (next59 g):=by
  let f:u.Row g ⊕ u.Row (next59 g)→{x:u.Point//u.blk x=g ∨ u.blk x=next59 g}:=
    Sum.elim (fun j=>⟨⟨g,j⟩,.inl rfl⟩) (fun j=>⟨⟨next59 g,j⟩,.inr rfl⟩)
  have ne:next59 g≠g:=(cycle59 (by have:=u.lo;omega) g).2.2.2.1
  have inj:Function.Injective f:=by
    rintro (x|x) (y|y) h <;> have hh:=congrArg Subtype.val h <;> simp [f,ne,Ne.symm ne] at hh ⊢ <;> exact hh
  have sur:Function.Surjective f:=by
    rintro ⟨⟨i,j⟩,h⟩
    change i=g ∨ i=next59 g at h
    rcases h with h|h
    · subst i;exact ⟨.inl j,rfl⟩
    subst i;exact ⟨.inr j,rfl⟩
  rw [←Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Fintype.card_sum,u.row,u.row]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dropped (g:Fin a):Nat.card (zset193 u.blk next59 g)=u.M g+u.M (prev59 g):=by
  have eq:zset193 u.blk next59 g={x|u.blk x=prev59 g ∨ u.blk x=next59 (prev59 g)}:=by
    ext x
    have f:next59 (u.blk x)=g ↔ u.blk x=prev59 g:=by
      constructor
      · intro h;rw [←h,u.back]
      intro h;rw [h,(cycle59 (by have:=u.lo;omega) g).2.1]
    change u.blk x=g ∨ next59 (u.blk x)=g ↔ _
    rw [f]
    simp only [Set.mem_ofPred_eq,(cycle59 (by have:=u.lo;omega) g).2.1,or_comm]
  rw [eq]
  change Nat.card {x:u.Point//u.blk x=prev59 g ∨ u.blk x=next59 (prev59 g)}=_
  rw [Nat.card_eq_fintype_card,u.adj,(cycle59 (by have:=u.lo;omega) g).2.1,Nat.add_comm]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dist (x:u.Link):
    u.blk (u.tail x)≠x.1 ∧ next59 (u.blk (u.tail x))≠x.1 ∧
    (u.blk (u.tail x)=next59 x.1→x.2.2=false):=by
  rcases x with ⟨i,j,_|_⟩ <;>obtain ⟨aa,an,bb,bn,_,aa',bb',ab,_⟩:=routes u.lo u.hi i
  · exact ⟨(cycle59 (by have:=u.lo;omega) i).2.2.2.1,ab,fun _=>rfl⟩
  rw [tail]
  split
  · exact ⟨aa,aa',fun e=>(an e).elim⟩
  exact ⟨bb,bb',fun e=>(bn e).elim⟩

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2PlanRoom -/
section
namespace RectangularH3.U2Jan.Room
open CentralPlan CentralCycle CentralRounding Split
noncomputable section
variable {a b c t r s m D F : ℕ}

variable (h : Conditions a b c t r m D F) (ss : s+a*b*c+2*r=r*(a+b+c))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def plan (h : Conditions a b c t r m D F) (ss : s+a*b*c+2*r=r*(a+b+c)) : Plan a where
  lo := h.lo
  hi := h.up
  D := D+2
  n i k := if k=0 then left (tab a b c t r s m D) D F i.val else if k=1 then right (tab a b c t r s m D) D F i.val else 1
  h := shared59 b r
  v i := last (tab a b c t r s m D) D F i.val
  one _ := rfl
  plenty := by
    intro i t ht
    obtain ⟨p,q,_⟩ := specification h ss i
    have w := h.wide
    split_ifs <;> omega
  first i := (specification h ss i).2.2.2.1
  last i := (specification h ss i).2.2.2.2.2

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem counts (i : Fin a) : ((plan h ss)).M i=count59 r i := (specification h ss i).2.2.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem size : Fintype.card ((plan h ss)).Point = r := by
  rw [Plan.total]
  exact (Finset.sum_congr rfl (fun i _ => counts h ss i)).trans (counts59 (by have := h.lo;omega) r)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wide (i : Fin a) : b+((plan h ss)).h i=((plan h ss)).M i+((plan h ss)).M (next59 i) := by
  rw [counts,counts]
  exact (specification h ss i).2.2.2.2.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem side (k : Fin a) (t : Fin 3) (ne : t≠2) : F≤((plan h ss)).n k t := by
  have alt : t=0 ∨ t=1 := by omega
  rcases alt with rfl|rfl
  · exact (specification h ss k).1
  exact (specification h ss k).2.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem shared (i : Fin a) : ((plan h ss)).h i=((tab a b c t r s m D)).d i.val := by
  change shared59 b r i=_
  rw [shared59,nextM (by have := h.lo;omega)]
  rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem plan_pay (i : Fin a) :
    let g := A i
    let j := prev59 i
    ((tab a b c t r s m D)).K i.val*((tab a b c t r s m D)).l i.val+(((plan h ss)).M g+((plan h ss)).M (prev59 g))+((plan h ss)).v i≤
      r+((plan h ss)).n i 0*((plan h ss)).h i+((plan h ss)).h i+((plan h ss)).n j 1*((plan h ss)).h j+((plan h ss)).v j := by
  have ha := h.lo
  have hp : 0<a := by omega
  have hn := (others ha h.size (i.val+1)).1
  obtain ⟨sh,hw⟩ := actual h ss
  have w := payment h sh hw i.isLt
  have v : ((tab a b c t r s m D)).N i.val+(M a r (i.val+1)+M a r (i.val+2))=r := hn
  dsimp only
  rw [counts,counts,A,(cycle59 (by omega) (next59 i)).1,twice hp,nextM hp,shared,shared]
  change ((tab a b c t r s m D)).K i.val*((tab a b c t r s m D)).l i.val + (M a r (i.val+2)+M a r (i.val+1)) + last (tab a b c t r s m D) D F i.val ≤
    r+left (tab a b c t r s m D) D F i.val*((tab a b c t r s m D)).d i.val+((tab a b c t r s m D)).d i.val+right (tab a b c t r s m D) D F (((tab a b c t r s m D)).prev i.val)*((tab a b c t r s m D)).d (((tab a b c t r s m D)).prev i.val)+
       last (tab a b c t r s m D) D F (((tab a b c t r s m D)).prev i.val)
  omega
end
end RectangularH3.U2Jan.Room
end

/- U2Split229 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def recv (i g:Fin a):Prop:=g=A i ∨ g=B i
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def runs (p:u.Point):Fin a:=send (u.blk p) (u.tag p)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def intended (x:u.Link) (g:Fin a):Prop:=
  if x.2.2 then g=u.pick x.1 x.2.1 else recv x.1 g
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def usable (g:Fin a) (p:u.Point):Prop:=
  (∀x,p=u.head x→g=x.1 ∨ u.intended x g) ∧
  (∀x,p=u.tail x→g=u.blk p ∨ g=u.runs p)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def live (g:Fin a) (p:u.Point):Prop:=
  (∀x,p=u.head x→x.2.2=false ∧ recv x.1 g) ∧
  (∀x,p=u.tail x→g=u.runs p)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem avoid (x:u.Link):
    u.runs (u.tail x)≠x.1 ∧ ¬recv x.1 (u.runs (u.tail x)):=by
  rcases x with ⟨i,j,_|_⟩ <;>
    obtain ⟨_,_,_,_,_,_,_,_,f₁,f₂,f₃,g₁,g₂,g₃,h₁,h₂,h₃⟩:=routes u.lo u.hi i
  · exact ⟨f₁,fun e=>e.elim f₂ f₃⟩
  rw [tail]
  split
  · exact ⟨g₁,fun e=>e.elim g₂ g₃⟩
  exact ⟨h₁,fun e=>e.elim h₂ h₃⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem other (x:u.Link):¬u.intended x (u.blk (u.tail x)):=by
  rcases x with ⟨i,j,_|_⟩ <;>obtain ⟨_,an,_,bn,d,_⟩:=routes u.lo u.hi i
  · exact fun e=>(show recv i (next59 i) from e).elim (Ne.symm an) (Ne.symm bn)
  change u.blk (u.tail ⟨i,j,true⟩)≠u.pick i j
  rw [tail,pick]
  split
  · exact Ne.symm d
  exact d

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem stop (g:Fin a) (x:u.Link) (h:u.usable g (u.head x)) (t:u.usable g (u.tail x)):False:=by
  have r:=h.1 x rfl
  rcases t.2 x rfl with e|e
  · rw [e] at r
    exact r.elim (u.dist x).1 (u.other x)
  rw [e] at r
  have v:=u.avoid x
  rcases r with w|w
  · exact v.1 w
  apply v.2
  unfold intended at w
  split at w
  · rw [w,pick]
    split
    · exact .inr rfl
    exact .inl rfl
  exact w

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sep {g:Fin a} {p q:u.Point} (v:u.usable g p) (w:u.usable g q)
    (h:u.label p=u.label q):p=q:=u.unique (u.usable g) (u.stop g) v w h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem allLive {g:Fin a} {p:u.Point} (w:u.live g p):u.usable g p:=by
  refine ⟨fun x h=>Or.inr ?_,fun x h=>Or.inr (w.2 x h)⟩
  obtain ⟨s,d⟩:=w.1 x h
  simpa [intended,s] using d

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem remote {g i:Fin a} (t:Fin (u.h i)) (d:recv i g) {p:u.Point}
    (w:u.live g p):u.label p≠u.R i t:=by
  let x:u.Link:=⟨i,t,true⟩
  change u.label p≠u.head x
  intro e
  unfold label at e
  split at e
  · rename_i h
    have z:u.tail x=p:=by rw [←u.hinj e];exact h.choose_spec
    have y:=w.2 x z.symm
    rw [←z] at y
    apply (u.avoid x).2
    rw [←y]
    exact d
  exact Bool.noConfusion (w.1 x e).1

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split227 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem keepAdj (g:Fin a) (x:u.Link)
    (h:u.blk (u.head x)=g ∨ u.blk (u.head x)=next59 g)
    (t:u.blk (u.tail x)=g ∨ u.blk (u.tail x)=next59 g):
    ∃j,u.head x=u.L g j:=by
  rw [(u.shape x).1] at h
  have v:=u.dist x
  rcases h with e|e
  · rcases t with p|p
    · exact (v.1 (p.trans e.symm)).elim
    have s:=v.2.2 (p.trans (congrArg next59 e.symm))
    rcases x with ⟨i,j,k⟩
    change i=g at e
    change k=false at s
    subst i k
    exact ⟨j,rfl⟩
  rcases t with p|p
  · exact (v.2.1 ((congrArg next59 p).trans e.symm)).elim
  exact (v.1 (p.trans e.symm)).elim

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cover (g:Fin a) (size:b+u.h g=u.M g+u.M (next59 g)):
    ∃e:Fin b↪u.Point,∀i,At218 u.blk u.frame g (e i) ∨ At218 u.blk u.frame (next59 g) (e i):=by
  classical
  let S:={p:u.Point//u.blk p=g ∨ u.blk p=next59 g}
  let f:Fin (u.h g)→S:=fun j=>⟨u.L g j,.inl rfl⟩
  have inj:Function.Injective f:=by
    intro i j he
    exact Fin.ext (congrArg (fun x:S=>u.num x.val) he)
  let T:={p:S//p∉Set.range f}
  have cnt:Fintype.card T=b:=by
    change Fintype.card {p:S//¬p∈Set.range f}=b
    rw [Fintype.card_subtype_compl (fun p:S=>p∈Set.range f)]
    have v:Fintype.card {p:S//p∈Set.range f}=u.h g:=by
      rw [←Fintype.card_congr (Equiv.ofInjective f inj),Fintype.card_fin]
    rw [v]
    have z:Fintype.card S=u.M g+u.M (next59 g):=u.adj g
    omega
  let E:Fin b ≃ T:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,cnt])
  let v:T→u.Point:=fun p=>u.label p.val.val
  let H:u.Point→Prop:=fun p=>(u.blk p=g ∨ u.blk p=next59 g) ∧ ∀j,p≠u.L g j
  have safe (p:T):H p.val.val:=
    ⟨p.val.property,fun j h=>p.property ⟨j,Subtype.ext h.symm⟩⟩
  have no (x:u.Link) (h:H (u.head x)) (t:H (u.tail x)):False:=by
    obtain ⟨j,e⟩:=u.keepAdj g x h.1 t.1
    exact h.2 j e
  have sep:Function.Injective v:=by
    intro p q eq
    exact Subtype.ext (Subtype.ext (u.unique H no (safe p) (safe q) eq))
  refine ⟨E.toEmbedding.trans ⟨v,sep⟩,fun i=>?_⟩
  have w:=u.own (E i).val.val
  rcases (E i).val.property with h|h
  · rw [h] at w;exact .inl w
  rw [h] at w;exact .inr w

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split228 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pt (k:u.Event):u.Point:=k.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def p (k:u.Event):u.Point:=u.L k.1.1 k.2
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def q (k:u.Event):u.Point:=u.R k.1.1 k.2
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def toG (k:u.Event):Fin a:=if u.tag k.1=2 then u.pick k.1.1 k.2 else send k.1.1 (u.tag k.1)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem table (size:∀g,b+u.h g=u.M g+u.M (next59 g)):
    Table218 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame b:=by
  refine ⟨fun _=>⟨rfl,rfl,rfl,rfl⟩,?_,?_,fun t=>u.cover (u.blk t) (size _)⟩
  · intro k h
    rw [toG,if_neg (show u.tag k.1≠2 from h)]
    rfl
  rintro ⟨x,j⟩
  obtain ⟨pl,qr⟩:=u.pair x.1 j
  refine ⟨_,_,pl,qr,Or.inl ⟨u.tail ⟨x.1,j,false⟩,rfl,u.incoming _⟩,?_⟩
  intro h g ne dg
  change u.tag x=2 at h
  change g≠(if u.tag x=2 then u.pick x.1 j else send x.1 (u.tag x)) at ne
  change g=A x.1 ∨ g=B x.1 at dg
  rw [if_pos h,pick] at ne
  refine Or.inl ⟨u.tail ⟨x.1,j,true⟩,?_,u.incoming _⟩
  rw [tail]
  split
  · rename_i lt
    rw [if_pos lt] at ne
    exact (dg.resolve_right ne).symm
  rename_i ge
  rw [if_neg ge] at ne
  exact (dg.resolve_left ne).symm

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem whole (i:Fin a) (t:Fin 3):entire208 u.blk u.tag (u.atPos i t):=by
  rintro j ⟨k,s,x⟩ h v
  change i=k at h
  change t=s at v
  subst k s
  exact ⟨x,rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem side (i:Fin a) (t:Fin 3) (ht:t≠2) {g:Fin a} (w:send i t=g):
    Side209 u.blk next59 A B u.tag u.pt u.p u.q u.toG g (u.atPos i t) (u.start i t ht):=by
  refine ⟨⟨fun _ _=>rfl,fun _ _=>rfl⟩,u.whole i t,fun _=>ht,fun _=>w,?_,?_⟩
  · intro j
    obtain ⟨aa,an,bb,bn,_⟩:=routes u.lo u.hi i
    change i≠g ∧ next59 i≠g
    rw [←w,send]
    split
    · exact ⟨Ne.symm bb,Ne.symm bn⟩
    exact ⟨Ne.symm aa,Ne.symm an⟩
  intro j l
  refine ⟨⟨u.atPos i t l,j⟩,rfl,?_,?_⟩
  · change (if t=2 then u.pick i j else send i t)=g
    rwa [if_neg ht]
  fin_cases t
  · exact .inl ⟨rfl,show (1:Fin 3)≠0 by decide⟩
  · exact .inr ⟨rfl,show (0:Fin 3)≠1 by decide⟩
  exact (ht rfl).elim

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split230 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pivot (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.Point:=
  if h:j.val<u.h i then u.L i ⟨j.val,h⟩ else u.atPos i t j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem info (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):
    u.blk (u.pivot i t j)=i ∧ u.num (u.pivot i t j)=j.val ∧
    u.tag (u.pivot i t j)=(if j.val<u.h i then 0 else t):=by
  rw [pivot]
  split
  · exact ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem plive (i:Fin a) (t:Fin 3) {g:Fin a} (w:send i t=g) (j:Fin (u.n i t)):
    u.live g (u.pivot i t j):=by
  rw [pivot]
  split
  · rename_i h
    let x:u.Link:=⟨i,⟨j.val,h⟩,false⟩
    change u.live g (u.head x)
    refine ⟨fun y eq=>?_,fun y eq=>(u.apart x y eq).elim⟩
    rw [←u.hinj eq]
    refine ⟨rfl,?_⟩
    change recv i g
    rw [←w,send]
    split
    · exact .inr rfl
    exact .inl rfl
  rename_i h
  refine ⟨fun x e=>?_,fun _ _=>w.symm⟩
  have eq:=congrArg u.blk e
  have ep:=congrArg u.num e
  rw [bpos,(u.shape x).1] at eq
  rw [npos,(u.shape x).2.1] at ep
  exact (h (by have y:=congrArg u.h eq;omega)).elim

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem notHead {p:u.Point} (h:u.h (u.blk p)≤u.num p):¬∃x,u.head x=p:=by
  rintro ⟨x,rfl⟩
  rw [(u.shape x).1,(u.shape x).2.1] at h
  exact (not_le.mpr x.2.1.isLt) h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem raw {p:u.Point} (h:¬∃x,u.head x=p) (t:¬∃x,u.tail x=p):
    u.label p=p ∧ u.frame p=.base p ∧ ∀g,u.usable g p:=by
  have v:u.label p=p:=by rw [label,dif_neg t]
  exact ⟨v,by rw [frame,dif_neg h,v],fun _=>
    ⟨fun x e=>(h ⟨x,e.symm⟩).elim,fun x e=>(t ⟨x,e.symm⟩).elim⟩⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem spare {p:u.Point} (h:3*u.D≤u.num p):
    u.label p=p ∧ u.frame p=.base p ∧ ∀g,u.usable g p:=by
  refine u.raw (u.notHead (by have:=u.last (u.blk p);omega)) ?_
  rintro ⟨x,rfl⟩
  exact (not_le.mpr (u.shape x).2.2.2.2.1) h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem single (i:Fin a):
    u.label (u.star i)=u.star i ∧ u.frame (u.star i)=.base (u.star i) ∧ ∀g,u.usable g (u.star i):=by
  apply u.raw
  · rintro ⟨x,e⟩
    have h:=congrArg u.tag e
    rw [(u.shape x).2.2.1] at h
    change (if x.2.2 then 1 else 0)=(2:Fin 3) at h
    split at h <;>omega
  rintro ⟨x,e⟩
  exact (u.shape x).2.2.2.2.2 (congrArg u.tag e)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rowOk (p:u.Point):u.usable (u.blk p) p:=
  ⟨fun x h=>.inl (by rw [h,(u.shape x).1]),fun _ _=>.inl rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pickOk {i g:Fin a} (j:Fin (u.h i)) (h:u.pick i j=g):u.usable g (u.R i j):=by
  let x:u.Link:=⟨i,j,true⟩
  change u.usable g (u.head x)
  refine ⟨fun y eq=>.inr ?_,fun y eq=>(u.apart x y eq).elim⟩
  rw [←u.hinj eq]
  exact h.symm

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split231 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def out (g i:Fin a):Prop:=i≠g ∧ next59 i≠g
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def marked (x:u.Point):Prop:=u.tag x=2 ∨ u.tag x=1 ∧ u.num x<u.h (u.blk x)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def idle (g:Fin a) (x:u.Point):Prop:=u.tag x≠2 ∧ 3*u.D≤u.num x ∧ u.runs x≠g

include u in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem outside {i g:Fin a} (h:recv i g):out g i:=by
  obtain ⟨aa,an,bb,bn,_⟩:=routes u.lo u.hi i
  rcases h with rfl|rfl
  · exact ⟨Ne.symm aa,Ne.symm an⟩
  exact ⟨Ne.symm bb,Ne.symm bn⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem direct {i g:Fin a} {t:Fin 3} (h:send i t=g):recv i g:=by
  rw [←h,send]
  split
  · exact .inr rfl
  exact .inl rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem clean (g:Fin a) (x:u.Point) (h:u.idle g x):¬u.marked x:=by
  have t:=u.last (u.blk x)
  unfold marked
  obtain ⟨a,b,_⟩:=h
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem plain (i:Fin a) (t:Fin 3) (ht:t≠2) {g:Fin a} (w:send i t=g)
    (j:Fin (u.n i t)):
    ¬u.marked (u.pivot i t j) ∧ ¬u.idle g (u.pivot i t j):=by
  have f:=u.info i t j
  have z:=u.last i
  unfold marked idle
  rw [f.1,f.2.1,f.2.2]
  split
  · omega
  rename_i h
  have e:u.runs (u.pivot i t j)=g:=by rw [pivot,dif_neg h];exact w
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def entry (i:Fin a) (t:Fin 3):Fin (u.n i t)↪u.Point:=
  ⟨u.pivot i t,by
    intro j k e
    have v:=congrArg u.num e
    rw [(u.info _ _ _).2.1,(u.info _ _ _).2.1] at v
    exact Fin.ext v⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem merge231 {X Y Z:Type} {f:X→Z} {k:Y→Z} (h:Function.Injective f) (e:Function.Injective k)
    (d:∀x y,f x≠k y):Function.Injective (Sum.elim f k):=by
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (h eq)
  · exact (d x y eq).elim
  · exact (d y x eq.symm).elim
  exact congrArg Sum.inr (e eq)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def house (g:Fin a):Fin (u.M g)↪u.Point:=
  (Fintype.equivOfCardEq (show Fintype.card (Fin (u.M g))=Fintype.card (u.Row g)
    by rw [Fintype.card_fin,u.row])).toEmbedding.trans
    ⟨fun j=>⟨g,j⟩,by intro j k h;simpa using h⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def kill (g:Fin a):Fin (u.M g)↪u.Point:=
  ⟨u.label ∘ u.house g,by
    intro i j e
    apply (u.house g).injective
    exact u.sep (g:=g) (u.rowOk (u.house g i)) (u.rowOk (u.house g j)) e⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem basis (g:Fin a) (i:Fin (u.M g)):At218 u.blk u.frame g (u.kill g i):=u.own (u.house g i)

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split234 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Sky (g:Fin a):={i:Fin a//out g i}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Ord (g:Fin a):={p:u.Point//out g (u.blk p) ∧ u.tag p≠2 ∧ u.runs p≠g}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Seat (g:Fin a):={p:u.Point//out g (u.blk p) ∧ u.idle g p}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ord (g:Fin a):u.Ord g↪u.Point:=⟨Subtype.val,Subtype.val_injective⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def station (g:Fin a):u.Seat g↪u.Point:=⟨Subtype.val,Subtype.val_injective⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def room (g:Fin a) (p:u.Ord g):Finset (u.Seat g):=
  Finset.univ.filter fun x=>u.blk p.val=u.blk x.val ∧ u.tag p.val=u.tag x.val

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem skyLe (g:Fin a):Fintype.card (Sky g)≤a:=by
  simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective
    (fun x:Sky g=>x.val) Subtype.val_injective)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ordLe (g:Fin a):Fintype.card (u.Ord g)≤Fintype.card u.Point:=
  Fintype.card_le_of_injective (u.ord g) (u.ord g).injective

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem roomSize (g:Fin a) (p:u.Ord g):
    u.n (u.blk p.val) (u.tag p.val)-3*u.D≤(u.room g p).card:=by
  let i:=u.blk p.val
  let t:=u.tag p.val
  let k:=u.n i t-3*u.D
  have bound (r:Fin k):3*u.D+r.val<u.n i t:=by unfold k at r;omega
  let place:Fin k→u.Point:=fun r=>u.atPos i t ⟨3*u.D+r.val,bound r⟩
  have prop (r:Fin k):out g (u.blk (place r)) ∧ u.idle g (place r):=
    ⟨p.property.1,p.property.2.1,Nat.le_add_right _ _,p.property.2.2⟩
  let f:Fin k→↥(u.room g p):=fun r=>⟨⟨place r,prop r⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,rfl,rfl⟩⟩
  have inj:Function.Injective f:=by
    intro x y e
    have v:3*u.D+x.val=3*u.D+y.val:=congrArg (fun z:↥(u.room g p)=>u.num z.val.val) e
    exact Fin.ext (Nat.add_left_cancel v)
  have z:=Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at z
  exact z

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem points (w:send i 0=g) (v:send j 1=g):
    Fintype.card u.Point≤u.M g+u.M (prev59 g)+u.n i 0+u.n j 1+
      Fintype.card (Sky g)+Fintype.card (u.Ord g):=by
  let f:(zset193 u.blk next59 g) ⊕ Fin (u.n i 0) ⊕ Fin (u.n j 1) ⊕ Sky g ⊕ u.Ord g→u.Point:=
    Sum.elim (fun x=>x.val) (Sum.elim (u.atPos i 0) (Sum.elim (u.atPos j 1)
      (Sum.elim (fun x=>u.star x.val) (u.ord g))))
  have sur:Function.Surjective f:=by
    rintro ⟨k,t,l⟩
    by_cases h:out g k
    · by_cases ht:t=2
      · subst t
        have y:Subsingleton (Fin (u.n k 2)):=by rw [u.one];infer_instance
        refine ⟨.inr (.inr (.inr (.inl ⟨k,h⟩))),?_⟩
        change u.star k=⟨k,2,l⟩
        exact congrArg (u.atPos k 2) (y.elim (⟨0,by rw [u.one];decide⟩:Fin (u.n k 2)) l)
      by_cases hs:send k t=g
      · have nx:Function.Injective (@next59 a):=Function.LeftInverse.injective (fun i=>u.back i)
        have z:t=0 ∨ t=1:=by omega
        rcases z with rfl|rfl
        · have e:k=i:=nx (nx (show A k=A i from hs.trans w.symm))
          subst k
          exact ⟨.inr (.inl l),rfl⟩
        have e:k=j:=nx (nx (nx (show B k=B j from hs.trans v.symm)))
        subst k
        exact ⟨.inr (.inr (.inl l)),rfl⟩
      exact ⟨.inr (.inr (.inr (.inr ⟨⟨k,t,l⟩,h,ht,hs⟩))),rfl⟩
    have e:k=g ∨ next59 k=g:=by unfold out at h;tauto
    exact ⟨.inl ⟨⟨k,t,l⟩,e⟩,rfl⟩
  have z:=Fintype.card_le_of_surjective f sur
  have h:=u.dropped g
  rw [Nat.card_eq_fintype_card] at h
  simp only [Fintype.card_sum,Fintype.card_fin,h] at z
  omega

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split232 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
variable {i j g:Fin a} {s:ℕ} {I:Type}
variable {marks:Extra91 s 0↪u.Point} {free:I↪u.Point}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Nodes (u:Plan a) (g:Fin a) (marks:Extra91 s 0↪u.Point) (free:I↪u.Point):Prop where
  pos:∀x,out g (u.blk (marks x))
  kind:∀x,u.marked (marks x)
  use:∀x,u.usable g (marks x)
  copy:∀x,u.label (marks x)=marks x
  other:∀x,out g (u.blk (free x))
  rest:∀x,u.idle g (free x)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def key (i j g:Fin a) (marks:Extra91 s 0↪u.Point) (free:I↪u.Point):
    Index212 (u.M g) (u.n i 0) (u.n j 1) s 0 I→u.Point:=
  Sum.elim (u.house g) (Sum.elim (u.entry i 0) (Sum.elim (u.entry j 1) (Sum.elim marks free)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gap231 (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g)
    (ne:i≠j):Function.Injective (u.key i j g marks free):=by
  have hi:out g i:=u.outside (direct w)
  have hj:out g j:=u.outside (direct v)
  have a (x:Fin (u.n i 0)):u.blk (u.entry i 0 x)=i:=(u.info i 0 x).1
  have b (x:Fin (u.n j 1)):u.blk (u.entry j 1 x)=j:=(u.info j 1 x).1
  have c (x:Fin (u.M g)):u.blk (u.house g x)=g:=rfl
  unfold key
  refine merge231 (u.house g).injective (merge231 (u.entry i 0).injective
    (merge231 (u.entry j 1).injective (merge231 marks.injective free.injective ?_) ?_) ?_) ?_
  · intro x y e
    exact u.clean g _ (d.rest y) (e ▸ d.kind x)
  · rintro x (y|y) e
    · exact (u.plain j 1 (by decide) v x).1 ((congrArg u.marked e).mpr (d.kind y))
    exact (u.plain j 1 (by decide) v x).2 ((congrArg (u.idle g) e).mpr (d.rest y))
  · rintro x (y|y|y) e
    · exact ne ((a x).symm.trans ((congrArg u.blk e).trans (b y)))
    · exact (u.plain i 0 (by decide) w x).1 ((congrArg u.marked e).mpr (d.kind y))
    exact (u.plain i 0 (by decide) w x).2 ((congrArg (u.idle g) e).mpr (d.rest y))
  rintro x (y|y|y|y) e
  · exact hi.1 ((a y).symm.trans ((congrArg u.blk e.symm).trans (c x)))
  · exact hj.1 ((b y).symm.trans ((congrArg u.blk e.symm).trans (c x)))
  · exact (d.pos y).1 ((congrArg u.blk e.symm).trans (c x))
  exact (d.other y).1 ((congrArg u.blk e.symm).trans (c x))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem licensed (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g):
    ∀x,u.usable g (u.key i j g marks free x):=by
  rintro (x|x|x|x|x)
  · exact u.rowOk (u.house g x)
  · exact u.allLive (u.plive i 0 w x)
  · exact u.allLive (u.plive j 1 v x)
  · exact d.use x
  exact (u.spare (d.rest x).2.1).2.2 g

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def code (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g) (ne:i≠j):
    Index212 (u.M g) (u.n i 0) (u.n j 1) s 0 I↪u.Point:=
  ⟨u.label ∘ u.key i j g marks free,fun {x y} e=>
    u.gap231 d w v ne (u.sep (u.licensed d w v x) (u.licensed d w v y) e)⟩

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split233 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
variable {i j g:Fin a} {s:ℕ} {I:Type}
variable {marks:Extra91 s 0↪u.Point} {free:I↪u.Point}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem locate (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g) (ne:i≠j):
    Locate219 (u.kill g) u.frame (u.atPos i 0) (u.atPos j 1) marks free (u.code d w v ne):=by
  let V:=u.code d w v ne
  have agree {k:Fin a} (e:recv k g) (l:Fin (u.h k)):Agree219 V (u.R k l):=
    ⟨fun x=>u.remote l e (u.plive i 0 w x),fun y=>u.remote l e (u.plive j 1 v y)⟩
  refine ⟨fun _=>rfl,?_,?_,fun x=>d.copy x,?_⟩
  · intro x
    change Safe219 V (u.frame (u.atPos i 0 x)) (u.label (u.pivot i 0 x))
    rw [pivot]
    split
    · rename_i h
      let l:Fin (u.h i):=⟨x.val,h⟩
      have eq:u.label (u.L i l)=u.L i l:=u.keep ⟨i,l,false⟩
      rw [eq]
      exact .inr ⟨_,.inl (u.pair i l).1,agree (direct w) l⟩
    rename_i h
    exact .inl (by rw [frame,dif_neg (u.notHead (p:=u.atPos i 0 x) (Nat.le_of_not_gt h))])
  · intro x
    change Safe219 V (u.frame (u.atPos j 1 x)) (u.label (u.pivot j 1 x))
    rw [pivot]
    split
    · rename_i h
      let l:Fin (u.h j):=⟨x.val,h⟩
      have eq:u.label (u.L j l)=u.L j l:=u.keep ⟨j,l,false⟩
      rw [eq]
      exact .inr ⟨_,.inr (u.pair j l).2,agree (direct v) l⟩
    rename_i h
    exact .inl (by rw [frame,dif_neg (u.notHead (p:=u.atPos j 1 x) (Nat.le_of_not_gt h))])
  intro x
  have h:=u.spare (d.rest x).2.1
  change u.frame (free x)=.base (u.label (free x))
  rw [h.1,h.2.1]

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split235 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def xL (i:Fin a) (x:Fin (u.h i-u.v i)):Fin (u.h i):=⟨u.v i+x.val,by omega⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def xR (j:Fin a) (x:Fin (u.v j)):Fin (u.h j):=Fin.castLE (u.first j) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Tokens (i j g:Fin a):=Sky g ⊕ Fin (u.h i-u.v i) ⊕ Fin (u.v j)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def numT (i j g:Fin a):ℕ:=Fintype.card (Sky g)+(u.h i-u.v i)+u.v j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tok (i j g:Fin a):Extra91 (u.numT i j g) 0 ≃ u.Tokens i j g:=
  (Equiv.sumEmpty (Fin (u.numT i j g)) (Fin 0)).trans
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      unfold Tokens
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      unfold numT
      omega))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def mark (i j g:Fin a):u.Tokens i j g→u.Point:=
  Sum.elim (fun x=>u.star x.val) (Sum.elim (fun x=>u.R i (u.xL i x)) (fun y=>u.R j (u.xR j y)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem distinct (g:Fin a) (ne:i≠j):Function.Injective (u.mark i j g):=by
  unfold mark
  refine merge231 ?_ (merge231 ?_ ?_ ?_) ?_
  · intro x y e
    exact Subtype.ext (congrArg u.blk e)
  · intro x y e
    have h:u.v i+x.val=u.v i+y.val:=congrArg u.num e
    exact Fin.ext (Nat.add_left_cancel h)
  · intro x y e
    exact Fin.ext (congrArg u.num e)
  · intro x y e
    exact ne (congrArg u.blk e)
  rintro x (y|y) e <;>exact (by decide : (2:Fin 3)≠1) (congrArg u.tag e)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def marks (g:Fin a) (ne:i≠j):Extra91 (u.numT i j g) 0↪u.Point:=
  (u.tok i j g).toEmbedding.trans ⟨_,u.distinct g ne⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem toL (x:Fin (u.h i-u.v i)) (w:send i 0=g):u.pick i (u.xL i x)=g:=by
  have h:¬(u.xL i x).val<u.v i:=by unfold xL;simp
  rw [pick,if_neg h]
  exact w
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem toR (x:Fin (u.v j)) (v:send j 1=g):u.pick j (u.xR j x)=g:=by
  rw [pick,if_pos (show (u.xR j x).val<u.v j from x.isLt)]
  exact v

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem markedAt (w:send i 0=g) (v:send j 1=g) (x:u.Tokens i j g):
    out g (u.blk (u.mark i j g x)) ∧ u.marked (u.mark i j g x) ∧
      u.usable g (u.mark i j g x) ∧ u.label (u.mark i j g x)=u.mark i j g x:=by
  rcases x with x|x|x
  · exact ⟨x.property,.inl rfl,(u.single x.val).2.2 g,(u.single x.val).1⟩
  · exact ⟨u.outside (direct w),.inr ⟨rfl,(u.xL i x).isLt⟩,
      u.pickOk _ (u.toL x w),u.keep ⟨i,u.xL i x,true⟩⟩
  exact ⟨u.outside (direct v),.inr ⟨rfl,(u.xR j x).isLt⟩,
      u.pickOk _ (u.toR x v),u.keep ⟨j,u.xR j x,true⟩⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nodes (w:send i 0=g) (v:send j 1=g) (ne:i≠j):Nodes u g (u.marks g ne) (u.station g):=by
  have z (x:Extra91 (u.numT i j g) 0):=u.markedAt w v (u.tok i j g x)
  exact ⟨fun x=>(z x).1,fun x=>(z x).2.1,fun x=>(z x).2.2.1,fun x=>(z x).2.2.2,
    fun x=>x.property.1,fun x=>x.property.2⟩

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split236 -/
section
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def origin (g:Fin a) (ne:i≠j) (x:Extra91 (u.numT i j g) 0):u.Point:=
  u.star (u.blk (u.marks g ne x))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pay (l:Fin (u.h i)) (dest:u.pick i l=g):
    Token220 u.blk A B u.pt u.p u.q u.toG u.tag u.frame g (u.star i) (u.R i l):=by
  have d:recv i g:=by
    rw [←dest,pick]
    split
    · exact .inr rfl
    exact .inl rfl
  refine .inr ⟨⟨u.star i,l⟩,u.L i l,?_,rfl,d,rfl,rfl,(u.pair i l).1,(u.pair i l).2⟩
  exact dest

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem star220 (w:send i 0=g) (v:send j 1=g) (ne:i≠j) (m:ℕ):
    Star220 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame g m (u.origin g ne) (u.marks g ne):=by
  have z:=u.nodes w v ne
  refine ⟨fun _=>rfl,fun x=>z.pos x,?_,?_⟩
  · rintro (x|x) (y|y) _ <;> first|rfl|exact Fin.elim0 x|exact Fin.elim0 y
  intro x
  change Token220 u.blk A B u.pt u.p u.q u.toG u.tag u.frame g
    (u.star (u.blk (u.mark i j g (u.tok i j g x)))) (u.mark i j g (u.tok i j g x))
  rcases u.tok i j g x with k|k|k
  · exact .inl (u.single k.val).2.1
  · exact u.pay _ (u.toL k w)
  exact u.pay _ (u.toR k v)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem local221 (w:send i 0=g) (v:send j 1=g) (ne:i≠j) (m:ℕ):
    Local221 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame g
      (u.atPos i 0) (u.atPos j 1) (u.start i 0 (by decide)) (u.start j 1 (by decide))
      m (u.origin g ne) (u.marks g ne) (u.ord g) (u.station g) (u.room g):=by
  refine ⟨u.side i 0 (by decide) w,u.side j 1 (by decide) v,?_,u.star220 w v ne m,?_,?_,
    fun x=>x.property.2.1,fun x=>x.property.1,fun _ _ h=>(Finset.mem_filter.mp h).2⟩
  · exact fun _ _ h=>ne (congrArg u.blk h)
  · intro x y e
    exact y.property.2.2 ((congrArg u.runs e).trans w)
  intro x y e
  exact y.property.2.2 ((congrArg u.runs e).trans v)

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2Split237 -/
section
open RectangularH3
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Cell (u:Plan a) (b c r:ℕ) (i j g:Fin a) (K m:ℕ):Prop where
  first:send i 0=g
  second:send j 1=g
  diff:i≠j
  len:b=u.M g+K
  height:c=u.M g+u.M (prev59 g)+(m+2)
  hd:u.h i+5≤m+2
  he:u.h j+5≤m+2
  hp:m+2≤u.n i 0
  hq:m+2≤u.n j 1
  low:a+2*u.D≤K
  vol:K*(m+2)+(u.M g+u.M (prev59 g))+u.v i≤
    r+u.n i 0*u.h i+u.h i+u.n j 1*u.h j+u.v j
  space:∀k t,t≠2→ r+(a+2*u.D)≤(u.n k t-3*u.D)*(m+2)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ready {K:ℕ} (size:Fintype.card u.Point=r) (h:Cell u b c r i j g K m):
    Ready204 b c u.blk next59 A B u.tag u.pt u.p u.q u.toG (Slot218.vec ∘ u.frame) g:=by
  have loc:=u.local221 h.first h.second h.diff m
  have nd:=u.nodes h.first h.second h.diff
  have z:=u.locate nd h.first h.second h.diff
  have hp:=h.hp
  have hq:=h.hq
  have hd:=h.hd
  have he:=h.he
  have cnt:u.numT i j g≤a+2*u.D:=by
    have :=skyLe g
    have :=u.last i
    have :=u.last j
    have :=u.first j
    unfold numT
    omega
  refine loc.ready _ z h.len (by rw [u.dropped];exact h.height)
    (u.basis g) (by omega) (by omega) ?_
  refine ample222 _ hp hq hd he (cnt.trans h.low) ?_ ?_
  · have pt:=u.points h.first h.second
    have vol:=h.vol
    have fst:=u.first i
    unfold numT
    rw [Nat.mul_succ (u.n i 0),Nat.mul_succ (u.n j 1)]
    omega
  intro x
  have w:=u.ordLe g
  have p:=h.space (u.blk x.val) (u.tag x.val) x.property.2.1
  have q:=Nat.mul_le_mul_right (m+2) (u.roomSize g x)
  exact le_trans (Nat.add_le_add (w.trans size.le) cnt) (p.trans q)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem grid (size:Fintype.card u.Point=r)
    (wide:∀g,b+u.h g=u.M g+u.M (next59 g))
    (cell:∀g,∃i j K m,Cell u b c r i j g K m):GridSpan a b c r:=by
  obtain ⟨d,h⟩:=(u.table wide).data
  refine finish204 size d h fun g=>?_
  obtain ⟨_,_,_,_,q⟩:=cell g
  exact u.ready size q

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2ClassCount -/
section
namespace RectangularH3.U2Jan.Split.Plan
open Finset Pack77
noncomputable section
open scoped Classical
variable {a m s K i₁ i₂ d e : ℕ} {I J : Type} [DecidableEq I] [Fintype J]

omit [Fintype J] in
/- A nonempty subfamily pays for its own size and the one-time extra cost.
    The different classes use disjoint sets of coordinates. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem union_cost (slots : J → Finset I)
    (same : ∀ x y, slots x=slots y ∨ Disjoint (slots x) (slots y))
    (cost : ∀ x (B : Finset J), (∀ y∈B, slots x=slots y) → B.card+s≤(slots x).card*m)
    (T : Finset J) (ht : T.Nonempty) : T.card+s≤(used95 slots T).card*m := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨x,hx⟩ := ht
    let B := T.filter (fun y => slots x=slots y)
    have hb : ∀ y∈B, slots x=slots y := fun _ e => (mem_filter.mp e).2
    have cx := cost x B hb
    have bsub : B⊆T := filter_subset _ _
    have xb : x∈B := mem_filter.mpr ⟨hx,rfl⟩
    let R := T \ B
    have rr : R ⊂ T := ⟨sdiff_subset,fun f => (mem_sdiff.mp (f hx)).2 xb⟩
    have dr : Disjoint (slots x) (used95 slots R) := by
      apply disjoint_left.mpr
      intro j h1 h2
      obtain ⟨y,hy,hj⟩ := mem_biUnion.mp h2
      obtain ⟨yt,yn⟩ := mem_sdiff.mp hy
      have ne : slots x ≠ slots y := fun e => yn (mem_filter.mpr ⟨yt,e⟩)
      exact disjoint_left.mp ((same x y).resolve_left ne) h1 hj
    have le : slots x ∪ used95 slots R ⊆ used95 slots T := by
      intro j hj
      rcases mem_union.mp hj with hj|hj
      · exact mem_biUnion.mpr ⟨x,hx,hj⟩
      obtain ⟨y,hy,hj⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨y,rr.1 hy,hj⟩
    have cap := Nat.mul_le_mul_right m (card_le_card le)
    rw [card_union_of_disjoint dr,Nat.add_mul] at cap
    have ct : R.card+B.card=T.card := card_sdiff_add_card_eq_card bsub
    by_cases ex : R.Nonempty
    · have cr := ih _ rr ex
      omega
    rw [not_nonempty_iff_eq_empty.mp ex,card_empty] at ct
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem supply (slots : J → Finset I)
    (hp : m+2≤ i₁) (hq : m+2≤ i₂) (hd : d+5≤m+2) (he : e+5≤m+2)
    (hs : s≤K) (vol : K*(m+2)≤ i₁*(d+1)+i₂*(e+1)+s+Fintype.card J)
    (space : ∀ B : Finset J, B.Nonempty → B.card+s≤(used95 slots B).card*(m+2)) :
    Cond95 i₁ d i₂ e K m s 0 slots := by
  intro T
  by_cases zero : T=∅
  · have u := bonus222 hp hq hd he hs
    have h : used95 slots T=∅ := by simp [zero,used95]
    rw [h,card_empty,Nat.sub_zero,zero,card_empty,Nat.sub_zero,H91]
    omega
  have h := space T (nonempty_iff_ne_empty.mpr zero)
  have t := rank222 hp hq (d:=d) (e:=e) (by omega) (by omega) (K-(used95 slots T).card)
  rw [Nat.sub_mul] at t
  unfold H91 gain91
  rw [Nat.sub_mul]
  omega

variable (u : Plan a) (g : Fin a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem room_cost (bound : ∀ k t, t≠2 →
    u.n k t+s≤(u.n k t-3*u.D)*m) (T : Finset (u.Ord g)) (ht : T.Nonempty) :
    T.card+s≤(used95 (u.room g) T).card*m := by
  refine union_cost (u.room g) ?_ ?_ T ht
  · intro x y
    by_cases e : u.blk x.val=u.blk y.val ∧ u.tag x.val=u.tag y.val
    · left
      simp only [room,e.1,e.2]
    right
    refine disjoint_left.mpr fun j hx hy => ?_
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    exact e ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  intro x B hb
  have cost := bound (u.blk x.val) (u.tag x.val) x.property.2.1
  have size := u.roomSize g x
  have pos : 0<(u.room g x).card := by
    by_contra! zero
    have n : 0<u.n (u.blk x.val) (u.tag x.val) :=
      lt_of_le_of_lt (Nat.zero_le _) x.val.2.2.isLt
    rw [show u.n (u.blk x.val) (u.tag x.val)-3*u.D=0 by omega,Nat.zero_mul] at cost
    omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  have eq (y : ↥B) : u.blk y.val.val=u.blk x.val ∧ u.tag y.val.val=u.tag x.val := by
    have w : j∈u.room g y.val := (hb y.val y.property) ▸ hj
    have a := (mem_filter.mp w).2
    have b := (mem_filter.mp hj).2
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  let f : ↥B → Fin (u.n (u.blk x.val) (u.tag x.val)) := fun y => ⟨u.num y.val.val, by
    rw [←(eq y).1,←(eq y).2]
    exact y.val.val.2.2.isLt⟩
  have inj : Function.Injective f := by
    intro y z e
    exact Subtype.ext (Subtype.ext (u.extP ((eq y).1.trans (eq z).1.symm)
      ((eq y).2.trans (eq z).2.symm) (congrArg Fin.val e)))
  have v := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at v
  exact (Nat.add_le_add_right v s).trans (cost.trans (Nat.mul_le_mul_right m size))
end
end RectangularH3.U2Jan.Split.Plan
end

/- U2ClassGrid -/
section
open RectangularH3
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Split
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure ClassCell (u:Plan a) (b c r:ℕ) (i j g:Fin a) (K m:ℕ):Prop where
  first:send i 0=g
  second:send j 1=g
  diff:i≠j
  len:b=u.M g+K
  height:c=u.M g+u.M (prev59 g)+(m+2)
  hd:u.h i+5≤m+2
  he:u.h j+5≤m+2
  hp:m+2≤u.n i 0
  hq:m+2≤u.n j 1
  low:a+2*u.D≤K
  vol:K*(m+2)+(u.M g+u.M (prev59 g))+u.v i≤
    r+u.n i 0*u.h i+u.h i+u.n j 1*u.h j+u.v j
  space:∀k t,t≠2→ u.n k t+(a+2*u.D)≤(u.n k t-3*u.D)*(m+2)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem readyClass {K:ℕ} (size:Fintype.card u.Point=r) (h:ClassCell u b c r i j g K m):
    Ready204 b c u.blk next59 A B u.tag u.pt u.p u.q u.toG (Slot218.vec ∘ u.frame) g:=by
  have loc:=u.local221 h.first h.second h.diff m
  have nd:=u.nodes h.first h.second h.diff
  have z:=u.locate nd h.first h.second h.diff
  have hp:=h.hp
  have hq:=h.hq
  have hd:=h.hd
  have he:=h.he
  have cnt:u.numT i j g≤a+2*u.D:=by
    have :=skyLe g
    have :=u.last i
    have :=u.last j
    have :=u.first j
    unfold numT
    omega
  refine loc.ready _ z h.len (by rw [u.dropped];exact h.height)
    (u.basis g) (by omega) (by omega) ?_
  refine supply _ hp hq hd he (cnt.trans h.low) ?_ ?_
  · have pt:=u.points h.first h.second
    have vol:=h.vol
    have fst:=u.first i
    unfold numT
    rw [Nat.mul_succ (u.n i 0),Nat.mul_succ (u.n j 1)]
    omega
  intro T ht
  refine u.room_cost g ?_ T ht
  intro k t ne
  exact (Nat.add_le_add_left cnt _).trans (h.space k t ne)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gridClass (size:Fintype.card u.Point=r)
    (wide:∀g,b+u.h g=u.M g+u.M (next59 g))
    (cell:∀g,∃i j K m,ClassCell u b c r i j g K m):GridSpan a b c r:=by
  obtain ⟨d,h⟩:=(u.table wide).data
  refine finish204 size d h fun g=>?_
  obtain ⟨_,_,_,_,q⟩:=cell g
  exact u.readyClass size q

end Plan
end
end RectangularH3.U2Jan.Split
end

/- U2RoomGrid -/
section
namespace RectangularH3.U2Jan.Room
open CentralPlan CentralCycle CentralRounding Split
noncomputable section
variable {a b c t r s m D F : ℕ}
variable (h : Conditions a b c t r m D F) (ss : s+a*b*c+2*r=r*(a+b+c))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cell (i : Fin a) :
    ((plan h ss)).ClassCell b c r i (prev59 i) (A i) (((tab a b c t r s m D)).K i.val) (((tab a b c t r s m D)).l i.val-2) := by
  have ha := h.lo
  have hp : 0<a := by omega
  have b1 := CentralRounding.range hp r (i.val+1)
  have b2 := CentralRounding.range hp r (i.val+2)
  rw [←h.size] at b1 b2
  have high := h.tall
  have lt := h.low
  have slim := h.short
  have cap : c-2*(m+1)≤((tab a b c t r s m D)).l i.val ∧ ((tab a b c t r s m D)).l i.val≤F := by
    dsimp only [tab];omega
  have e : ((tab a b c t r s m D)).l i.val-2+2=((tab a b c t r s m D)).l i.val := by omega
  refine ⟨rfl,?_,Ne.symm (cycle59 (by omega) i).2.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change next59 (next59 (next59 (prev59 i)))=A i
    rw [(cycle59 (by omega) i).2.1];rfl
  · rw [counts,A,twice hp];dsimp only [tab];omega
  · rw [counts,counts,A,(cycle59 (by omega) (next59 i)).1,twice hp,nextM hp,e]
    dsimp only [tab];omega
  · have f : ((plan h ss)).h i≤D+2 := ((plan h ss)).last i
    omega
  · have f : ((plan h ss)).h (prev59 i)≤D+2 := ((plan h ss)).last _
    omega
  · rw [e];exact cap.2.trans (side h ss i 0 (by decide))
  · rw [e];exact cap.2.trans (side h ss (prev59 i) 1 (by decide))
  · change a+2*(D+2)≤b-M a r (i.val+2)
    omega
  · rw [e];exact plan_pay h ss i
  intro k j ne
  rw [e]
  change ((plan h ss)).n k j+(a+2*(D+2))≤(((plan h ss)).n k j-3*(D+2))*((tab a b c t r s m D)).l i.val
  rw [←Nat.add_assoc]
  have z := side h ss k j ne
  have f := h.wide
  have ax := h.space.trans (Nat.mul_le_mul_left _ cap.1)
  have inc := Nat.mul_le_mul_left (((plan h ss)).n k j-F) (show 1≤((tab a b c t r s m D)).l i.val by omega)
  rw [Nat.mul_one] at inc
  rw [show ((plan h ss)).n k j-3*(D+2)=(((plan h ss)).n k j-F)+(F-3*(D+2)) by omega,Nat.add_mul]
  omega

include h ss in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem grid : GridSpan a b c r := by
  refine ((plan h ss)).gridClass (size h ss) (wide h ss) (fun g => ?_)
  have ha := h.lo
  have e : A (prev59 (prev59 g))=g := by
    rw [A,(cycle59 (by omega) (prev59 g)).2.1,(cycle59 (by omega) g).2.1]
  have q := cell h ss (prev59 (prev59 g))
  rw [e] at q
  exact ⟨_,_,_,_,q⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rank_eq (lo : 5≤a) : CertificateScope.rank a b c=expected a b c := by
  unfold expected CertificateScope.rank
  rw [Nat.ceilDiv_eq_add_pred_div,show a+b+c-2=a+b-2+c by omega]
  rw [show a*b*c+(a+b-2+c)-1=a*b*c+(a+b-2+c-1) by omega]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem checked (ok : check a b c=true) : GridSpan a b c (expected a b c) := by
  have cond := conditions ok
  dsimp only at cond
  rw [←rank_eq cond.lo]
  exact grid cond (slack cond.lo rfl)

end
end RectangularH3.U2Jan.Room
end

/- U2RoomCone -/
section
namespace RectangularH3.U2Jan.Room
open CentralRate
variable {a b c L t r m D F : ℕ}

/- An infinite strip verified through the two-group construction, including
    all rounding residues of the expected rank. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cone_bounds (lo : 5≤a) (up : a≤8) (hb : 6000≤b)
    (low : b≤20*t) (high : 6*t≤b) (hl : L+2=a+b)
    (rk : r=CertificateScope.rank a b (L+t)) (ms : m=r/a) (dd : D=2*m-b) :
    130≤D ∧ b+D=2*m ∧ 13*D≤b+5 ∧ 2*D+6≤t := by
  have rank : r=(a*b*(L+t)+(2*L+t-1))/(2*L+t) := by
    rw [rk,CertificateScope.rank,show a+b-2=L by omega,show L+(L+t)=2*L+t by omega]
  obtain ⟨hm,dn,du,dt⟩ := removeFloors lo (by omega) hl up (by omega) (by omega) rank ms
  rw [←dd] at dn du dt
  have d0 : 130≤D := by
    have k := Nat.mul_le_mul_left (D+2) (show 5*(2*L+t)≤11*b by omega)
    rw [Nat.mul_left_comm (D+2) 5,Nat.mul_left_comm (D+2) 11,Nat.mul_comm (D+2) b] at k
    have z : 5*t<11*(D+2) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=b)
      rw [Nat.mul_left_comm b 5,Nat.mul_left_comm b 11]
      omega
    omega
  have d1 : 13*D≤b+5 := by
    have k := Nat.mul_le_mul_left b (show 13*t≤2*L+t by omega)
    rw [Nat.mul_left_comm b 13] at k
    have z : 5*(13*D) < 5*b+26 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2*L+t)
      rw [Nat.add_mul,Nat.mul_assoc 5,Nat.mul_assoc 13,Nat.mul_assoc 5]
      omega
    omega
  have d2 : 2*D+6≤t := by
    have k := Nat.mul_le_mul_right t (show 41*b≤20*(2*L+t) by omega)
    rw [Nat.mul_assoc 41,Nat.mul_assoc 20,Nat.mul_comm (2*L+t) t] at k
    have z : 41*(5*D)<100*t+82 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2*L+t)
      rw [Nat.add_mul,Nat.mul_assoc 41,Nat.mul_assoc 5,Nat.mul_assoc 100]
      omega
    omega
  exact ⟨d0,by omega,d1,d2⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem uniform (lo : 5≤a) (up : a≤8) (hb : 6000≤b)
    (low : b≤20*t) (high : 6*t≤b) (hl : L+2=a+b)
    (rk : r=CertificateScope.rank a b (L+t)) (ms : m=r/a) (dd : D=2*m-b)
    (ff : F=19*m/40) : Conditions a b (L+t) t r m D F := by
  obtain ⟨d0,md,d1,d2⟩ := cone_bounds lo up hb low high hl rk ms dd
  have lg : 13*(D+2)≤4*F := by omega
  have w : width b t≤5*m := by unfold width;omega
  have pay : width b t+F*(2*D+2)<m*D := by
    have h := Nat.mul_le_mul_right (2*D+2) (show 40*F≤19*m by omega)
    have z := Nat.mul_le_mul_left m d0
    rw [Nat.mul_assoc 40,Nat.mul_assoc 19,Nat.mul_add m,Nat.mul_left_comm m 2,
      Nat.mul_comm m 2] at h
    rw [Nat.mul_comm m 130] at z
    omega
  refine ⟨lo,up,by omega,by omega,ms,md,by omega,by omega,pay,by omega,by omega,
    by omega,by omega,?_⟩
  have z := Nat.mul_le_mul_left (F-3*(D+2)) (show 22≤L+t-2*(m+1) by omega)
  rw [Nat.mul_comm _ 22] at z
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cone (lo : 5≤a) (up : a≤8) (hb : 6000≤b) (low : b≤20*t) (high : 6*t≤b) :
    GridSpan a b (a+b-2+t) (expected a b (a+b-2+t)) := by
  have h := uniform lo up hb low high (L:=a+b-2) (by omega) rfl rfl rfl rfl
  rw [←rank_eq lo]
  exact grid h (slack lo rfl)
end RectangularH3.U2Jan.Room
end

/- U2CompactA -/
section
/- Adapted from 223, 224, 225, 226, 227, 228, 229, 230. All special transfers are directed to B. -/
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def A (i:Fin a):Fin a:=next59 (next59 i)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def B (i:Fin a):Fin a:=next59 (A i)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def sel (a:ℕ):Fin 3:=if a=5 then 1 else 0
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def send (i:Fin a) (t:Fin 3):Fin a:=if t=1 then B i else A i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def route223 (a:ℕ):Prop:=∀i:Fin a,
  A i≠i ∧ A i≠next59 i ∧ B i≠i ∧ B i≠next59 i ∧ B i≠A i ∧
  next59 (A i)≠i ∧ next59 (B i)≠i ∧ next59 (next59 i)≠i ∧
  send (next59 i) 1≠i ∧ send (next59 i) 1≠A i ∧ send (next59 i) 1≠B i ∧
  send (A i) 0≠i ∧ send (A i) 0≠A i ∧ send (A i) 0≠B i ∧
  send (B i) (sel a)≠i ∧ send (B i) (sel a)≠A i ∧ send (B i) (sel a)≠B i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
instance (a:ℕ):Decidable (route223 a):=by unfold route223;infer_instance
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem routes (lo:5≤a) (hi:a≤8):route223 a:=by
  have h:a=5 ∨ a=6 ∨ a=7 ∨ a=8:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Plan (a:ℕ) where
  lo:5≤a
  hi:a≤8
  D:ℕ
  n:Fin a→Fin 3→ℕ
  h:Fin a→ℕ
  v:Fin a→ℕ
  one:∀i,n i 2=1
  plenty:∀i t,t≠2→2*D≤n i t
  first:∀i,v i≤h i
  last:∀i,h i≤D
  allB:∀i,v i=h i

namespace Plan
variable (u:Plan a)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Point:=Σ i:Fin a,Σ t:Fin 3,Fin (u.n i t)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Link:=Σ i:Fin a,Fin (u.h i) × Bool
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Event:=Σ x:u.Point,Fin (u.h x.1)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def blk (x:u.Point):Fin a:=x.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tag (x:u.Point):Fin 3:=x.2.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def num (x:u.Point):ℕ:=x.2.2.val
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def atPos (i:Fin a) (t:Fin 3):Fin (u.n i t)↪u.Point:=
  ⟨fun j=>⟨i,t,j⟩,by intro j k eq;simpa using eq⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def start (i:Fin a) (t:Fin 3) (ht:t≠2):Fin (u.h i)↪Fin (u.n i t):=
  Fin.castLEEmb (by have:=u.last i;have:=u.plenty i t ht;omega)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def L (i:Fin a) (j:Fin (u.h i)):u.Point:=u.atPos i 0 (u.start i 0 (by decide) j)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def R (i:Fin a) (j:Fin (u.h i)):u.Point:=u.atPos i 1 (u.start i 1 (by decide) j)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def star (i:Fin a):u.Point:=u.atPos i 2 ⟨0,by rw [u.one];decide⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem extP {x y:u.Point} (i:u.blk x=u.blk y) (t:u.tag x=u.tag y) (v:u.num x=u.num y):x=y:=by
  rcases x with ⟨k,t₁,j⟩
  rcases y with ⟨k',t₂,j'⟩
  change k=k' at i
  change t₁=t₂ at t
  subst k' t₂
  rw [show j=j' from Fin.ext v]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def head: u.Link→u.Point
  | ⟨i,j,false⟩=>u.L i j
  | ⟨i,j,true⟩=>u.R i j
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pick (i:Fin a) (j:Fin (u.h i)):Fin a:=if j.val<u.v i then B i else A i
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def place (i:Fin a) (t:Fin 3) (ht:t≠2) (k:ℕ) (hk:k<u.D):u.Point:=
  u.atPos i t ⟨u.D+k,by have:=u.plenty i t ht;omega⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tail: u.Link→u.Point
  | ⟨i,j,false⟩=>u.place (next59 i) 1 (by decide) j.val (by have:=u.last i;omega)
  | ⟨i,j,true⟩=>u.place (A i) 0 (by decide) j.val (by have:=u.last i;omega)

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem bpos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.blk (u.atPos i t j)=i:=rfl
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem tpos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.tag (u.atPos i t j)=t:=rfl
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem npos (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.num (u.atPos i t j)=j.val:=rfl
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
@[simp] theorem sta (i:Fin a) (t:Fin 3) (h:t≠2) (j:Fin (u.h i)):
    (u.start i t h j).val=j.val:=rfl
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem shape (x:u.Link):u.blk (u.head x)=x.1 ∧ u.num (u.head x)=x.2.1.val ∧
    u.tag (u.head x)=(if x.2.2 then 1 else 0) ∧
    u.D≤u.num (u.tail x) ∧ u.num (u.tail x)<2*u.D ∧ u.tag (u.tail x)≠2:=by
  rcases x with ⟨i,j,_|_⟩ <;>have :=u.last i
  · exact ⟨rfl,rfl,rfl,show u.D≤u.D+j.val by omega,show u.D+j.val<2*u.D by omega,by exact (by decide : (1:Fin 3)≠2)⟩
  refine ⟨rfl,rfl,rfl,?_⟩
  exact ⟨show u.D≤u.D+j.val by omega,show u.D+j.val<2*u.D by omega,by exact (by decide : (0:Fin 3)≠2)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem hinj:Function.Injective u.head:=by
  rintro ⟨i,j,t⟩ ⟨k,l,s⟩ eq
  have a:=congrArg u.blk eq
  rw [(u.shape _).1,(u.shape _).1] at a
  change i=k at a
  subst k
  have h:=congrArg u.num eq
  rw [(u.shape _).2.1,(u.shape _).2.1] at h
  have e:j=l:=Fin.ext h
  subst l
  have y:=congrArg u.tag eq
  rw [(u.shape _).2.2.1,(u.shape _).2.2.1] at y
  cases t <;>cases s <;> first|rfl|exact ((by decide : (0:Fin 3)≠1) y).elim|exact ((by decide : (1:Fin 3)≠0) y).elim

include u in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem back (i:Fin a):prev59 (next59 i)=i:=(cycle59 (by have:=u.lo;omega) i).1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def source (a:ℕ) (x:Fin a) (t:Fin 3) (n D:ℕ):Fin a:=
  if 2*D≤n then prev59 (prev59 (prev59 x)) else
  if t=1 then prev59 x else prev59 (prev59 x)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem recover (x:u.Link):
    source a (u.blk (u.tail x)) (u.tag (u.tail x)) (u.num (u.tail x)) u.D=x.1 ∧
    (if 2*u.D≤u.num (u.tail x) then u.num (u.tail x)-2*u.D else u.num (u.tail x)-u.D)=x.2.1.val ∧
    (decide (2*u.D≤u.num (u.tail x) ∨ u.tag (u.tail x)≠1))=x.2.2:=by
  rcases x with ⟨i,j,_|_⟩ <;>have :=u.last i
  · simp [source,tail,place,show ¬2*u.D≤u.D+j.val by omega,u.back]
  change source a (A i) 0 (u.D+j.val) u.D=i ∧
      (if 2*u.D≤u.D+j.val then u.D+j.val-2*u.D else u.D+j.val-u.D)=j.val ∧
      (decide (2*u.D≤u.D+j.val ∨ (0:Fin 3)≠1))=true
  simp [source,A,show ¬2*u.D≤u.D+j.val by omega,u.back]


set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem tinj:Function.Injective u.tail:=by
  rintro ⟨i,j,t⟩ ⟨k,l,s⟩ eq
  have h:=u.recover ⟨i,j,t⟩
  rw [eq] at h
  have a:=u.recover ⟨k,l,s⟩
  have b:k=i:=a.1.symm.trans h.1
  subst k
  have c:l=j:=Fin.ext (a.2.1.symm.trans h.2.1)
  have d:s=t:=a.2.2.symm.trans h.2.2
  subst s l
  rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem apart (x y:u.Link):u.head x≠u.tail y:=by
  intro e
  have h:=(u.shape x).2.1
  rw [e] at h
  have:=u.last x.1
  have:=(u.shape y).2.2.2.1
  omega
end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def label (p:u.Point):u.Point:=
  if h:∃x,u.tail x=p then u.head h.choose else p

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem copy (x:u.Link):u.label (u.tail x)=u.head x:=by
  have h:∃y,u.tail y=u.tail x:=⟨x,rfl⟩
  rw [label,dif_pos h,u.tinj h.choose_spec]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem keep (x:u.Link):u.label (u.head x)=u.head x:=by
  rw [label,dif_neg]
  exact fun ⟨y,e⟩=>u.apart x y e.symm

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem unique (S:u.Point→Prop) (no:∀x,S (u.head x)→S (u.tail x)→False)
    {p q:u.Point} (hp:S p) (hq:S q) (he:u.label p=u.label q):p=q:=by
  unfold label at he
  split at he
  · rename_i h
    split at he
    · rename_i k
      exact h.choose_spec.symm.trans ((congrArg u.tail (u.hinj he)).trans k.choose_spec)
    exact (no _ (he.symm ▸ hq) (h.choose_spec.symm ▸ hp)).elim
  split at he
  · rename_i h
    exact (no _ (he ▸ hp) (h.choose_spec.symm ▸ hq)).elim
  exact he

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def frame (p:u.Point):Slot218 u.Point:=
  if h:∃x,u.head x=p then
    let i:=h.choose.1
    let j:=h.choose.2.1
    if h.choose.2.2 then .right (u.L i j) (u.R i j) else .left (u.L i j) (u.R i j)
  else .base (u.label p)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pair (i:Fin a) (j:Fin (u.h i)):
    u.frame (u.L i j)=.left (u.L i j) (u.R i j) ∧
    u.frame (u.R i j)=.right (u.L i j) (u.R i j):=by
  have aux (b:Bool):
      u.frame (u.head ⟨i,j,b⟩)=
      if b then .right (u.L i j) (u.R i j) else .left (u.L i j) (u.R i j):=by
    have h:∃x,u.head x=u.head ⟨i,j,b⟩:=⟨_,rfl⟩
    rw [frame,dif_pos h,u.hinj h.choose_spec]
  exact ⟨aux false,aux true⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem incoming (x:u.Link):u.frame (u.tail x)=.base (u.head x):=by
  rw [frame,dif_neg,u.copy]
  exact fun ⟨y,e⟩=>u.apart y x e

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem own (p:u.Point):At218 u.blk u.frame (u.blk p) (u.label p):=by
  by_cases h:∃x,u.head x=p
  · obtain ⟨x,rfl⟩:=h
    rw [u.keep,(u.shape x).1]
    rcases x with ⟨i,j,_|_⟩ <;>
      exact .inr ⟨u.L i j,u.R i j,_,_,rfl,rfl,(u.pair i j).1,(u.pair i j).2,by first | exact .inl rfl | exact .inr rfl⟩
  exact .inl ⟨p,rfl,by rw [frame,dif_neg h]⟩
end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Row (i:Fin a):=Σ t:Fin 3,Fin (u.n i t)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def M (i:Fin a):ℕ:=u.n i 0+u.n i 1+1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem row (i:Fin a):Fintype.card (u.Row i)=u.M i:=by
  simp only [Row,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_succ]
  change u.n i 0+(u.n i 1+(u.n i 2+0))=_
  rw [u.one,M];omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem total:Fintype.card u.Point=∑i,u.M i:=by
  change Fintype.card (Σi,u.Row i)=_
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _=>u.row i

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem adj (g:Fin a):Fintype.card {x:u.Point//u.blk x=g ∨ u.blk x=next59 g}=
    u.M g+u.M (next59 g):=by
  let f:u.Row g ⊕ u.Row (next59 g)→{x:u.Point//u.blk x=g ∨ u.blk x=next59 g}:=
    Sum.elim (fun j=>⟨⟨g,j⟩,.inl rfl⟩) (fun j=>⟨⟨next59 g,j⟩,.inr rfl⟩)
  have ne:next59 g≠g:=(cycle59 (by have:=u.lo;omega) g).2.2.2.1
  have inj:Function.Injective f:=by
    rintro (x|x) (y|y) h <;> have hh:=congrArg Subtype.val h <;> simp [f,ne,Ne.symm ne] at hh ⊢ <;> exact hh
  have sur:Function.Surjective f:=by
    rintro ⟨⟨i,j⟩,h⟩
    change i=g ∨ i=next59 g at h
    rcases h with h|h
    · subst i;exact ⟨.inl j,rfl⟩
    subst i;exact ⟨.inr j,rfl⟩
  rw [←Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Fintype.card_sum,u.row,u.row]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dropped (g:Fin a):Nat.card (zset193 u.blk next59 g)=u.M g+u.M (prev59 g):=by
  have eq:zset193 u.blk next59 g={x|u.blk x=prev59 g ∨ u.blk x=next59 (prev59 g)}:=by
    ext x
    have f:next59 (u.blk x)=g ↔ u.blk x=prev59 g:=by
      constructor
      · intro h;rw [←h,u.back]
      intro h;rw [h,(cycle59 (by have:=u.lo;omega) g).2.1]
    change u.blk x=g ∨ next59 (u.blk x)=g ↔ _
    rw [f]
    simp only [Set.mem_ofPred_eq,(cycle59 (by have:=u.lo;omega) g).2.1,or_comm]
  rw [eq]
  change Nat.card {x:u.Point//u.blk x=prev59 g ∨ u.blk x=next59 (prev59 g)}=_
  rw [Nat.card_eq_fintype_card,u.adj,(cycle59 (by have:=u.lo;omega) g).2.1,Nat.add_comm]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem dist (x:u.Link):
    u.blk (u.tail x)≠x.1 ∧ next59 (u.blk (u.tail x))≠x.1 ∧
    (u.blk (u.tail x)=next59 x.1→x.2.2=false):=by
  rcases x with ⟨i,j,_|_⟩ <;>obtain ⟨aa,an,bb,bn,_,aa',bb',ab,_⟩:=routes u.lo u.hi i
  · exact ⟨(cycle59 (by have:=u.lo;omega) i).2.2.2.1,ab,fun _=>rfl⟩
  exact ⟨aa,aa',fun e=>(an e).elim⟩

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem keepAdj (g:Fin a) (x:u.Link)
    (h:u.blk (u.head x)=g ∨ u.blk (u.head x)=next59 g)
    (t:u.blk (u.tail x)=g ∨ u.blk (u.tail x)=next59 g):
    ∃j,u.head x=u.L g j:=by
  rw [(u.shape x).1] at h
  have v:=u.dist x
  rcases h with e|e
  · rcases t with p|p
    · exact (v.1 (p.trans e.symm)).elim
    have s:=v.2.2 (p.trans (congrArg next59 e.symm))
    rcases x with ⟨i,j,k⟩
    change i=g at e
    change k=false at s
    subst i k
    exact ⟨j,rfl⟩
  rcases t with p|p
  · exact (v.2.1 ((congrArg next59 p).trans e.symm)).elim
  exact (v.1 (p.trans e.symm)).elim

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cover (g:Fin a) (size:b+u.h g=u.M g+u.M (next59 g)):
    ∃e:Fin b↪u.Point,∀i,At218 u.blk u.frame g (e i) ∨ At218 u.blk u.frame (next59 g) (e i):=by
  classical
  let S:={p:u.Point//u.blk p=g ∨ u.blk p=next59 g}
  let f:Fin (u.h g)→S:=fun j=>⟨u.L g j,.inl rfl⟩
  have inj:Function.Injective f:=by
    intro i j he
    exact Fin.ext (congrArg (fun x:S=>u.num x.val) he)
  let T:={p:S//p∉Set.range f}
  have cnt:Fintype.card T=b:=by
    change Fintype.card {p:S//¬p∈Set.range f}=b
    rw [Fintype.card_subtype_compl (fun p:S=>p∈Set.range f)]
    have v:Fintype.card {p:S//p∈Set.range f}=u.h g:=by
      rw [←Fintype.card_congr (Equiv.ofInjective f inj),Fintype.card_fin]
    rw [v]
    have z:Fintype.card S=u.M g+u.M (next59 g):=u.adj g
    omega
  let E:Fin b ≃ T:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,cnt])
  let v:T→u.Point:=fun p=>u.label p.val.val
  let H:u.Point→Prop:=fun p=>(u.blk p=g ∨ u.blk p=next59 g) ∧ ∀j,p≠u.L g j
  have safe (p:T):H p.val.val:=
    ⟨p.val.property,fun j h=>p.property ⟨j,Subtype.ext h.symm⟩⟩
  have no (x:u.Link) (h:H (u.head x)) (t:H (u.tail x)):False:=by
    obtain ⟨j,e⟩:=u.keepAdj g x h.1 t.1
    exact h.2 j e
  have sep:Function.Injective v:=by
    intro p q eq
    exact Subtype.ext (Subtype.ext (u.unique H no (safe p) (safe q) eq))
  refine ⟨E.toEmbedding.trans ⟨v,sep⟩,fun i=>?_⟩
  have w:=u.own (E i).val.val
  rcases (E i).val.property with h|h
  · rw [h] at w;exact .inl w
  rw [h] at w;exact .inr w

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pt (k:u.Event):u.Point:=k.1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def p (k:u.Event):u.Point:=u.L k.1.1 k.2
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def q (k:u.Event):u.Point:=u.R k.1.1 k.2
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def toG (k:u.Event):Fin a:=if u.tag k.1=2 then u.pick k.1.1 k.2 else send k.1.1 (u.tag k.1)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem table (size:∀g,b+u.h g=u.M g+u.M (next59 g)):
    Table218 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame b:=by
  refine ⟨fun _=>⟨rfl,rfl,rfl,rfl⟩,?_,?_,fun t=>u.cover (u.blk t) (size _)⟩
  · intro k h
    rw [toG,if_neg (show u.tag k.1≠2 from h)]
    rfl
  rintro ⟨x,j⟩
  obtain ⟨pl,qr⟩:=u.pair x.1 j
  refine ⟨_,_,pl,qr,Or.inl ⟨u.tail ⟨x.1,j,false⟩,rfl,u.incoming _⟩,?_⟩
  intro h g ne dg
  change u.tag x=2 at h
  change g≠(if u.tag x=2 then u.pick x.1 j else send x.1 (u.tag x)) at ne
  change g=A x.1 ∨ g=B x.1 at dg
  rw [if_pos h,pick] at ne
  refine Or.inl ⟨u.tail ⟨x.1,j,true⟩,?_,u.incoming _⟩
  rw [if_pos (show j.val<u.v x.1 by rw [u.allB];exact j.isLt)] at ne
  exact (dg.resolve_right ne).symm

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem whole (i:Fin a) (t:Fin 3):entire208 u.blk u.tag (u.atPos i t):=by
  rintro j ⟨k,s,x⟩ h v
  change i=k at h
  change t=s at v
  subst k s
  exact ⟨x,rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem side (i:Fin a) (t:Fin 3) (ht:t≠2) {g:Fin a} (w:send i t=g):
    Side209 u.blk next59 A B u.tag u.pt u.p u.q u.toG g (u.atPos i t) (u.start i t ht):=by
  refine ⟨⟨fun _ _=>rfl,fun _ _=>rfl⟩,u.whole i t,fun _=>ht,fun _=>w,?_,?_⟩
  · intro j
    obtain ⟨aa,an,bb,bn,_⟩:=routes u.lo u.hi i
    change i≠g ∧ next59 i≠g
    rw [←w,send]
    split
    · exact ⟨Ne.symm bb,Ne.symm bn⟩
    exact ⟨Ne.symm aa,Ne.symm an⟩
  intro j l
  refine ⟨⟨u.atPos i t l,j⟩,rfl,?_,?_⟩
  · change (if t=2 then u.pick i j else send i t)=g
    rwa [if_neg ht]
  fin_cases t
  · exact .inl ⟨rfl,show (1:Fin 3)≠0 by decide⟩
  · exact .inr ⟨rfl,show (0:Fin 3)≠1 by decide⟩
  exact (ht rfl).elim

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def recv (i g:Fin a):Prop:=g=A i ∨ g=B i
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def runs (p:u.Point):Fin a:=send (u.blk p) (u.tag p)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def intended (x:u.Link) (g:Fin a):Prop:=
  if x.2.2 then g=u.pick x.1 x.2.1 else recv x.1 g
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def usable (g:Fin a) (p:u.Point):Prop:=
  (∀x,p=u.head x→g=x.1 ∨ u.intended x g) ∧
  (∀x,p=u.tail x→g=u.blk p ∨ g=u.runs p)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def live (g:Fin a) (p:u.Point):Prop:=
  (∀x,p=u.head x→x.2.2=false ∧ recv x.1 g) ∧
  (∀x,p=u.tail x→g=u.runs p)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem avoid (x:u.Link):
    u.runs (u.tail x)≠x.1 ∧ ¬recv x.1 (u.runs (u.tail x)):=by
  rcases x with ⟨i,j,_|_⟩ <;>
    obtain ⟨_,_,_,_,_,_,_,_,f₁,f₂,f₃,g₁,g₂,g₃,h₁,h₂,h₃⟩:=routes u.lo u.hi i
  · exact ⟨f₁,fun e=>e.elim f₂ f₃⟩
  exact ⟨g₁,fun e=>e.elim g₂ g₃⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem other (x:u.Link):¬u.intended x (u.blk (u.tail x)):=by
  rcases x with ⟨i,j,_|_⟩ <;>obtain ⟨_,an,_,bn,d,_⟩:=routes u.lo u.hi i
  · exact fun e=>(show recv i (next59 i) from e).elim (Ne.symm an) (Ne.symm bn)
  change u.blk (u.tail ⟨i,j,true⟩)≠u.pick i j
  rw [pick,if_pos (show j.val<u.v i by rw [u.allB];exact j.isLt)]
  exact Ne.symm d

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem stop (g:Fin a) (x:u.Link) (h:u.usable g (u.head x)) (t:u.usable g (u.tail x)):False:=by
  have r:=h.1 x rfl
  rcases t.2 x rfl with e|e
  · rw [e] at r
    exact r.elim (u.dist x).1 (u.other x)
  rw [e] at r
  have v:=u.avoid x
  rcases r with w|w
  · exact v.1 w
  apply v.2
  unfold intended at w
  split at w
  · rw [w,pick]
    split
    · exact .inr rfl
    exact .inl rfl
  exact w

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem sep {g:Fin a} {p q:u.Point} (v:u.usable g p) (w:u.usable g q)
    (h:u.label p=u.label q):p=q:=u.unique (u.usable g) (u.stop g) v w h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem allLive {g:Fin a} {p:u.Point} (w:u.live g p):u.usable g p:=by
  refine ⟨fun x h=>Or.inr ?_,fun x h=>Or.inr (w.2 x h)⟩
  obtain ⟨s,d⟩:=w.1 x h
  simpa [intended,s] using d

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem remote {g i:Fin a} (t:Fin (u.h i)) (d:recv i g) {p:u.Point}
    (w:u.live g p):u.label p≠u.R i t:=by
  let x:u.Link:=⟨i,t,true⟩
  change u.label p≠u.head x
  intro e
  unfold label at e
  split at e
  · rename_i h
    have z:u.tail x=p:=by rw [←u.hinj e];exact h.choose_spec
    have y:=w.2 x z.symm
    rw [←z] at y
    apply (u.avoid x).2
    rw [←y]
    exact d
  exact Bool.noConfusion (w.1 x e).1

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def pivot (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):u.Point:=
  if h:j.val<u.h i then u.L i ⟨j.val,h⟩ else u.atPos i t j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem info (i:Fin a) (t:Fin 3) (j:Fin (u.n i t)):
    u.blk (u.pivot i t j)=i ∧ u.num (u.pivot i t j)=j.val ∧
    u.tag (u.pivot i t j)=(if j.val<u.h i then 0 else t):=by
  rw [pivot]
  split
  · exact ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem plive (i:Fin a) (t:Fin 3) {g:Fin a} (w:send i t=g) (j:Fin (u.n i t)):
    u.live g (u.pivot i t j):=by
  rw [pivot]
  split
  · rename_i h
    let x:u.Link:=⟨i,⟨j.val,h⟩,false⟩
    change u.live g (u.head x)
    refine ⟨fun y eq=>?_,fun y eq=>(u.apart x y eq).elim⟩
    rw [←u.hinj eq]
    refine ⟨rfl,?_⟩
    change recv i g
    rw [←w,send]
    split
    · exact .inr rfl
    exact .inl rfl
  rename_i h
  refine ⟨fun x e=>?_,fun _ _=>w.symm⟩
  have eq:=congrArg u.blk e
  have ep:=congrArg u.num e
  rw [bpos,(u.shape x).1] at eq
  rw [npos,(u.shape x).2.1] at ep
  exact (h (by have y:=congrArg u.h eq;omega)).elim

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem notHead {p:u.Point} (h:u.h (u.blk p)≤u.num p):¬∃x,u.head x=p:=by
  rintro ⟨x,rfl⟩
  rw [(u.shape x).1,(u.shape x).2.1] at h
  exact (not_le.mpr x.2.1.isLt) h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem raw {p:u.Point} (h:¬∃x,u.head x=p) (t:¬∃x,u.tail x=p):
    u.label p=p ∧ u.frame p=.base p ∧ ∀g,u.usable g p:=by
  have v:u.label p=p:=by rw [label,dif_neg t]
  exact ⟨v,by rw [frame,dif_neg h,v],fun _=>
    ⟨fun x e=>(h ⟨x,e.symm⟩).elim,fun x e=>(t ⟨x,e.symm⟩).elim⟩⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem spare {p:u.Point} (h:2*u.D≤u.num p):
    u.label p=p ∧ u.frame p=.base p ∧ ∀g,u.usable g p:=by
  refine u.raw (u.notHead (by have:=u.last (u.blk p);omega)) ?_
  rintro ⟨x,rfl⟩
  exact (not_le.mpr (u.shape x).2.2.2.2.1) h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem single (i:Fin a):
    u.label (u.star i)=u.star i ∧ u.frame (u.star i)=.base (u.star i) ∧ ∀g,u.usable g (u.star i):=by
  apply u.raw
  · rintro ⟨x,e⟩
    have h:=congrArg u.tag e
    rw [(u.shape x).2.2.1] at h
    change (if x.2.2 then 1 else 0)=(2:Fin 3) at h
    split at h <;>omega
  rintro ⟨x,e⟩
  exact (u.shape x).2.2.2.2.2 (congrArg u.tag e)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rowOk (p:u.Point):u.usable (u.blk p) p:=
  ⟨fun x h=>.inl (by rw [h,(u.shape x).1]),fun _ _=>.inl rfl⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pickOk {i g:Fin a} (j:Fin (u.h i)) (h:u.pick i j=g):u.usable g (u.R i j):=by
  let x:u.Link:=⟨i,j,true⟩
  change u.usable g (u.head x)
  refine ⟨fun y eq=>.inr ?_,fun y eq=>(u.apart x y eq).elim⟩
  rw [←u.hinj eq]
  exact h.symm

end Plan
end
end RectangularH3.U2Jan.Compact
end

/- U2CompactB -/
section
/- Adapted from 231, 232, 233, 234, 235, 236. All special transfers are directed to B. -/
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def out (g i:Fin a):Prop:=i≠g ∧ next59 i≠g
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def marked (x:u.Point):Prop:=u.tag x=2 ∨ u.tag x=1 ∧ u.num x<u.h (u.blk x)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def idle (g:Fin a) (x:u.Point):Prop:=u.tag x≠2 ∧ 2*u.D≤u.num x ∧ u.runs x≠g

include u in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem outside {i g:Fin a} (h:recv i g):out g i:=by
  obtain ⟨aa,an,bb,bn,_⟩:=routes u.lo u.hi i
  rcases h with rfl|rfl
  · exact ⟨Ne.symm aa,Ne.symm an⟩
  exact ⟨Ne.symm bb,Ne.symm bn⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem direct {i g:Fin a} {t:Fin 3} (h:send i t=g):recv i g:=by
  rw [←h,send]
  split
  · exact .inr rfl
  exact .inl rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem clean (g:Fin a) (x:u.Point) (h:u.idle g x):¬u.marked x:=by
  have t:=u.last (u.blk x)
  unfold marked
  obtain ⟨a,b,_⟩:=h
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem plain (i:Fin a) (t:Fin 3) (ht:t≠2) {g:Fin a} (w:send i t=g)
    (j:Fin (u.n i t)):
    ¬u.marked (u.pivot i t j) ∧ ¬u.idle g (u.pivot i t j):=by
  have f:=u.info i t j
  have z:=u.last i
  unfold marked idle
  rw [f.1,f.2.1,f.2.2]
  split
  · omega
  rename_i h
  have e:u.runs (u.pivot i t j)=g:=by rw [pivot,dif_neg h];exact w
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def entry (i:Fin a) (t:Fin 3):Fin (u.n i t)↪u.Point:=
  ⟨u.pivot i t,by
    intro j k e
    have v:=congrArg u.num e
    rw [(u.info _ _ _).2.1,(u.info _ _ _).2.1] at v
    exact Fin.ext v⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem merge231 {X Y Z:Type} {f:X→Z} {k:Y→Z} (h:Function.Injective f) (e:Function.Injective k)
    (d:∀x y,f x≠k y):Function.Injective (Sum.elim f k):=by
  rintro (x|x) (y|y) eq
  · exact congrArg Sum.inl (h eq)
  · exact (d x y eq).elim
  · exact (d y x eq.symm).elim
  exact congrArg Sum.inr (e eq)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def house (g:Fin a):Fin (u.M g)↪u.Point:=
  (Fintype.equivOfCardEq (show Fintype.card (Fin (u.M g))=Fintype.card (u.Row g)
    by rw [Fintype.card_fin,u.row])).toEmbedding.trans
    ⟨fun j=>⟨g,j⟩,by intro j k h;simpa using h⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def kill (g:Fin a):Fin (u.M g)↪u.Point:=
  ⟨u.label ∘ u.house g,by
    intro i j e
    apply (u.house g).injective
    exact u.sep (g:=g) (u.rowOk (u.house g i)) (u.rowOk (u.house g j)) e⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem basis (g:Fin a) (i:Fin (u.M g)):At218 u.blk u.frame g (u.kill g i):=u.own (u.house g i)

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
variable {i j g:Fin a} {s:ℕ} {I:Type}
variable {marks:Extra91 s 0↪u.Point} {free:I↪u.Point}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure Nodes (u:Plan a) (g:Fin a) (marks:Extra91 s 0↪u.Point) (free:I↪u.Point):Prop where
  pos:∀x,out g (u.blk (marks x))
  kind:∀x,u.marked (marks x)
  use:∀x,u.usable g (marks x)
  copy:∀x,u.label (marks x)=marks x
  other:∀x,out g (u.blk (free x))
  rest:∀x,u.idle g (free x)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def key (i j g:Fin a) (marks:Extra91 s 0↪u.Point) (free:I↪u.Point):
    Index212 (u.M g) (u.n i 0) (u.n j 1) s 0 I→u.Point:=
  Sum.elim (u.house g) (Sum.elim (u.entry i 0) (Sum.elim (u.entry j 1) (Sum.elim marks free)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gap231 (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g)
    (ne:i≠j):Function.Injective (u.key i j g marks free):=by
  have hi:out g i:=u.outside (direct w)
  have hj:out g j:=u.outside (direct v)
  have a (x:Fin (u.n i 0)):u.blk (u.entry i 0 x)=i:=(u.info i 0 x).1
  have b (x:Fin (u.n j 1)):u.blk (u.entry j 1 x)=j:=(u.info j 1 x).1
  have c (x:Fin (u.M g)):u.blk (u.house g x)=g:=rfl
  unfold key
  refine merge231 (u.house g).injective (merge231 (u.entry i 0).injective
    (merge231 (u.entry j 1).injective (merge231 marks.injective free.injective ?_) ?_) ?_) ?_
  · intro x y e
    exact u.clean g _ (d.rest y) (e ▸ d.kind x)
  · rintro x (y|y) e
    · exact (u.plain j 1 (by decide) v x).1 ((congrArg u.marked e).mpr (d.kind y))
    exact (u.plain j 1 (by decide) v x).2 ((congrArg (u.idle g) e).mpr (d.rest y))
  · rintro x (y|y|y) e
    · exact ne ((a x).symm.trans ((congrArg u.blk e).trans (b y)))
    · exact (u.plain i 0 (by decide) w x).1 ((congrArg u.marked e).mpr (d.kind y))
    exact (u.plain i 0 (by decide) w x).2 ((congrArg (u.idle g) e).mpr (d.rest y))
  rintro x (y|y|y|y) e
  · exact hi.1 ((a y).symm.trans ((congrArg u.blk e.symm).trans (c x)))
  · exact hj.1 ((b y).symm.trans ((congrArg u.blk e.symm).trans (c x)))
  · exact (d.pos y).1 ((congrArg u.blk e.symm).trans (c x))
  exact (d.other y).1 ((congrArg u.blk e.symm).trans (c x))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem licensed (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g):
    ∀x,u.usable g (u.key i j g marks free x):=by
  rintro (x|x|x|x|x)
  · exact u.rowOk (u.house g x)
  · exact u.allLive (u.plive i 0 w x)
  · exact u.allLive (u.plive j 1 v x)
  · exact d.use x
  exact (u.spare (d.rest x).2.1).2.2 g

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def code (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g) (ne:i≠j):
    Index212 (u.M g) (u.n i 0) (u.n j 1) s 0 I↪u.Point:=
  ⟨u.label ∘ u.key i j g marks free,fun {x y} e=>
    u.gap231 d w v ne (u.sep (u.licensed d w v x) (u.licensed d w v y) e)⟩

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
variable {i j g:Fin a} {s:ℕ} {I:Type}
variable {marks:Extra91 s 0↪u.Point} {free:I↪u.Point}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem locate (d:Nodes u g marks free) (w:send i 0=g) (v:send j 1=g) (ne:i≠j):
    Locate219 (u.kill g) u.frame (u.atPos i 0) (u.atPos j 1) marks free (u.code d w v ne):=by
  let V:=u.code d w v ne
  have agree {k:Fin a} (e:recv k g) (l:Fin (u.h k)):Agree219 V (u.R k l):=
    ⟨fun x=>u.remote l e (u.plive i 0 w x),fun y=>u.remote l e (u.plive j 1 v y)⟩
  refine ⟨fun _=>rfl,?_,?_,fun x=>d.copy x,?_⟩
  · intro x
    change Safe219 V (u.frame (u.atPos i 0 x)) (u.label (u.pivot i 0 x))
    rw [pivot]
    split
    · rename_i h
      let l:Fin (u.h i):=⟨x.val,h⟩
      have eq:u.label (u.L i l)=u.L i l:=u.keep ⟨i,l,false⟩
      rw [eq]
      exact .inr ⟨_,.inl (u.pair i l).1,agree (direct w) l⟩
    rename_i h
    exact .inl (by rw [frame,dif_neg (u.notHead (p:=u.atPos i 0 x) (Nat.le_of_not_gt h))])
  · intro x
    change Safe219 V (u.frame (u.atPos j 1 x)) (u.label (u.pivot j 1 x))
    rw [pivot]
    split
    · rename_i h
      let l:Fin (u.h j):=⟨x.val,h⟩
      have eq:u.label (u.L j l)=u.L j l:=u.keep ⟨j,l,false⟩
      rw [eq]
      exact .inr ⟨_,.inr (u.pair j l).2,agree (direct v) l⟩
    rename_i h
    exact .inl (by rw [frame,dif_neg (u.notHead (p:=u.atPos j 1 x) (Nat.le_of_not_gt h))])
  intro x
  have h:=u.spare (d.rest x).2.1
  change u.frame (free x)=.base (u.label (free x))
  rw [h.1,h.2.1]

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Sky (g:Fin a):={i:Fin a//out g i}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Ord (g:Fin a):={p:u.Point//out g (u.blk p) ∧ u.tag p≠2 ∧ u.runs p≠g}
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Seat (g:Fin a):={p:u.Point//out g (u.blk p) ∧ u.idle g p}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def ord (g:Fin a):u.Ord g↪u.Point:=⟨Subtype.val,Subtype.val_injective⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def station (g:Fin a):u.Seat g↪u.Point:=⟨Subtype.val,Subtype.val_injective⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def room (g:Fin a) (p:u.Ord g):Finset (u.Seat g):=
  Finset.univ.filter fun x=>u.blk p.val=u.blk x.val ∧ u.tag p.val=u.tag x.val

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem skyLe (g:Fin a):Fintype.card (Sky g)≤a:=by
  simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective
    (fun x:Sky g=>x.val) Subtype.val_injective)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ordLe (g:Fin a):Fintype.card (u.Ord g)≤Fintype.card u.Point:=
  Fintype.card_le_of_injective (u.ord g) (u.ord g).injective

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem roomSize (g:Fin a) (p:u.Ord g):
    u.n (u.blk p.val) (u.tag p.val)-2*u.D≤(u.room g p).card:=by
  let i:=u.blk p.val
  let t:=u.tag p.val
  let k:=u.n i t-2*u.D
  have bound (r:Fin k):2*u.D+r.val<u.n i t:=by unfold k at r;omega
  let place:Fin k→u.Point:=fun r=>u.atPos i t ⟨2*u.D+r.val,bound r⟩
  have prop (r:Fin k):out g (u.blk (place r)) ∧ u.idle g (place r):=
    ⟨p.property.1,p.property.2.1,Nat.le_add_right _ _,p.property.2.2⟩
  let f:Fin k→↥(u.room g p):=fun r=>⟨⟨place r,prop r⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,rfl,rfl⟩⟩
  have inj:Function.Injective f:=by
    intro x y e
    have v:2*u.D+x.val=2*u.D+y.val:=congrArg (fun z:↥(u.room g p)=>u.num z.val.val) e
    exact Fin.ext (Nat.add_left_cancel v)
  have z:=Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at z
  exact z

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem points (w:send i 0=g) (v:send j 1=g):
    Fintype.card u.Point≤u.M g+u.M (prev59 g)+u.n i 0+u.n j 1+
      Fintype.card (Sky g)+Fintype.card (u.Ord g):=by
  let f:(zset193 u.blk next59 g) ⊕ Fin (u.n i 0) ⊕ Fin (u.n j 1) ⊕ Sky g ⊕ u.Ord g→u.Point:=
    Sum.elim (fun x=>x.val) (Sum.elim (u.atPos i 0) (Sum.elim (u.atPos j 1)
      (Sum.elim (fun x=>u.star x.val) (u.ord g))))
  have sur:Function.Surjective f:=by
    rintro ⟨k,t,l⟩
    by_cases h:out g k
    · by_cases ht:t=2
      · subst t
        have y:Subsingleton (Fin (u.n k 2)):=by rw [u.one];infer_instance
        refine ⟨.inr (.inr (.inr (.inl ⟨k,h⟩))),?_⟩
        change u.star k=⟨k,2,l⟩
        exact congrArg (u.atPos k 2) (y.elim (⟨0,by rw [u.one];decide⟩:Fin (u.n k 2)) l)
      by_cases hs:send k t=g
      · have nx:Function.Injective (@next59 a):=Function.LeftInverse.injective (fun i=>u.back i)
        have z:t=0 ∨ t=1:=by omega
        rcases z with rfl|rfl
        · have e:k=i:=nx (nx (show A k=A i from hs.trans w.symm))
          subst k
          exact ⟨.inr (.inl l),rfl⟩
        have e:k=j:=nx (nx (nx (show B k=B j from hs.trans v.symm)))
        subst k
        exact ⟨.inr (.inr (.inl l)),rfl⟩
      exact ⟨.inr (.inr (.inr (.inr ⟨⟨k,t,l⟩,h,ht,hs⟩))),rfl⟩
    have e:k=g ∨ next59 k=g:=by unfold out at h;tauto
    exact ⟨.inl ⟨⟨k,t,l⟩,e⟩,rfl⟩
  have z:=Fintype.card_le_of_surjective f sur
  have h:=u.dropped g
  rw [Nat.card_eq_fintype_card] at h
  simp only [Fintype.card_sum,Fintype.card_fin,h] at z
  omega

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def xL (i:Fin a) (x:Fin (u.h i-u.v i)):Fin (u.h i):=⟨u.v i+x.val,by omega⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def xR (j:Fin a) (x:Fin (u.v j)):Fin (u.h j):=Fin.castLE (u.first j) x

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
abbrev Tokens (i j g:Fin a):=Sky g ⊕ Fin (u.h i-u.v i) ⊕ Fin (u.v j)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def numT (i j g:Fin a):ℕ:=Fintype.card (Sky g)+(u.h i-u.v i)+u.v j

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def tok (i j g:Fin a):Extra91 (u.numT i j g) 0 ≃ u.Tokens i j g:=
  (Equiv.sumEmpty (Fin (u.numT i j g)) (Fin 0)).trans
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      unfold Tokens
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
      unfold numT
      omega))
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def mark (i j g:Fin a):u.Tokens i j g→u.Point:=
  Sum.elim (fun x=>u.star x.val) (Sum.elim (fun x=>u.R i (u.xL i x)) (fun y=>u.R j (u.xR j y)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem distinct (g:Fin a) (ne:i≠j):Function.Injective (u.mark i j g):=by
  unfold mark
  refine merge231 ?_ (merge231 ?_ ?_ ?_) ?_
  · intro x y e
    exact Subtype.ext (congrArg u.blk e)
  · intro x y e
    have h:u.v i+x.val=u.v i+y.val:=congrArg u.num e
    exact Fin.ext (Nat.add_left_cancel h)
  · intro x y e
    exact Fin.ext (congrArg u.num e)
  · intro x y e
    exact ne (congrArg u.blk e)
  rintro x (y|y) e <;>exact (by decide : (2:Fin 3)≠1) (congrArg u.tag e)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def marks (g:Fin a) (ne:i≠j):Extra91 (u.numT i j g) 0↪u.Point:=
  (u.tok i j g).toEmbedding.trans ⟨_,u.distinct g ne⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem toL (x:Fin (u.h i-u.v i)) (w:send i 0=g):u.pick i (u.xL i x)=g:=by
  have h:¬(u.xL i x).val<u.v i:=by unfold xL;simp
  rw [pick,if_neg h]
  exact w
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem toR (x:Fin (u.v j)) (v:send j 1=g):u.pick j (u.xR j x)=g:=by
  rw [pick,if_pos (show (u.xR j x).val<u.v j from x.isLt)]
  exact v

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem markedAt (w:send i 0=g) (v:send j 1=g) (x:u.Tokens i j g):
    out g (u.blk (u.mark i j g x)) ∧ u.marked (u.mark i j g x) ∧
      u.usable g (u.mark i j g x) ∧ u.label (u.mark i j g x)=u.mark i j g x:=by
  rcases x with x|x|x
  · exact ⟨x.property,.inl rfl,(u.single x.val).2.2 g,(u.single x.val).1⟩
  · exact ⟨u.outside (direct w),.inr ⟨rfl,(u.xL i x).isLt⟩,
      u.pickOk _ (u.toL x w),u.keep ⟨i,u.xL i x,true⟩⟩
  exact ⟨u.outside (direct v),.inr ⟨rfl,(u.xR j x).isLt⟩,
      u.pickOk _ (u.toR x v),u.keep ⟨j,u.xR j x,true⟩⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem nodes (w:send i 0=g) (v:send j 1=g) (ne:i≠j):Nodes u g (u.marks g ne) (u.station g):=by
  have z (x:Extra91 (u.numT i j g) 0):=u.markedAt w v (u.tok i j g x)
  exact ⟨fun x=>(z x).1,fun x=>(z x).2.1,fun x=>(z x).2.2.1,fun x=>(z x).2.2.2,
    fun x=>x.property.1,fun x=>x.property.2⟩

end Plan
end
end RectangularH3.U2Jan.Compact

open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def origin (g:Fin a) (ne:i≠j) (x:Extra91 (u.numT i j g) 0):u.Point:=
  u.star (u.blk (u.marks g ne x))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem pay (l:Fin (u.h i)) (dest:u.pick i l=g):
    Token220 u.blk A B u.pt u.p u.q u.toG u.tag u.frame g (u.star i) (u.R i l):=by
  have d:recv i g:=by
    rw [←dest,pick]
    split
    · exact .inr rfl
    exact .inl rfl
  refine .inr ⟨⟨u.star i,l⟩,u.L i l,?_,rfl,d,rfl,rfl,(u.pair i l).1,(u.pair i l).2⟩
  exact dest

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem star220 (w:send i 0=g) (v:send j 1=g) (ne:i≠j) (m:ℕ):
    Star220 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame g m (u.origin g ne) (u.marks g ne):=by
  have z:=u.nodes w v ne
  refine ⟨fun _=>rfl,fun x=>z.pos x,?_,?_⟩
  · rintro (x|x) (y|y) _ <;> first|rfl|exact Fin.elim0 x|exact Fin.elim0 y
  intro x
  change Token220 u.blk A B u.pt u.p u.q u.toG u.tag u.frame g
    (u.star (u.blk (u.mark i j g (u.tok i j g x)))) (u.mark i j g (u.tok i j g x))
  rcases u.tok i j g x with k|k|k
  · exact .inl (u.single k.val).2.1
  · exact u.pay _ (u.toL k w)
  exact u.pay _ (u.toR k v)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem local221 (w:send i 0=g) (v:send j 1=g) (ne:i≠j) (m:ℕ):
    Local221 u.blk next59 A B u.tag u.pt u.p u.q u.toG u.frame g
      (u.atPos i 0) (u.atPos j 1) (u.start i 0 (by decide)) (u.start j 1 (by decide))
      m (u.origin g ne) (u.marks g ne) (u.ord g) (u.station g) (u.room g):=by
  refine ⟨u.side i 0 (by decide) w,u.side j 1 (by decide) v,?_,u.star220 w v ne m,?_,?_,
    fun x=>x.property.2.1,fun x=>x.property.1,fun _ _ h=>(Finset.mem_filter.mp h).2⟩
  · exact fun _ _ h=>ne (congrArg u.blk h)
  · intro x y e
    exact y.property.2.2 ((congrArg u.runs e).trans w)
  intro x y e
  exact y.property.2.2 ((congrArg u.runs e).trans v)

end Plan
end
end RectangularH3.U2Jan.Compact
end

/- U2CompactC -/
section
/- Adapted from ClassCount, ClassGrid. All special transfers are directed to B. -/
namespace RectangularH3.U2Jan.Compact.Plan
open Finset Pack77
noncomputable section
open scoped Classical
variable {a m s K i₁ i₂ d e : ℕ} {I J : Type} [DecidableEq I] [Fintype J]

omit [Fintype J] in
/- A nonempty subfamily pays for its own size and the one-time extra cost.
    The different classes use disjoint sets of coordinates. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem union_cost (slots : J → Finset I)
    (same : ∀ x y, slots x=slots y ∨ Disjoint (slots x) (slots y))
    (cost : ∀ x (B : Finset J), (∀ y∈B, slots x=slots y) → B.card+s≤(slots x).card*m)
    (T : Finset J) (ht : T.Nonempty) : T.card+s≤(used95 slots T).card*m := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨x,hx⟩ := ht
    let B := T.filter (fun y => slots x=slots y)
    have hb : ∀ y∈B, slots x=slots y := fun _ e => (mem_filter.mp e).2
    have cx := cost x B hb
    have bsub : B⊆T := filter_subset _ _
    have xb : x∈B := mem_filter.mpr ⟨hx,rfl⟩
    let R := T \ B
    have rr : R ⊂ T := ⟨sdiff_subset,fun f => (mem_sdiff.mp (f hx)).2 xb⟩
    have dr : Disjoint (slots x) (used95 slots R) := by
      apply disjoint_left.mpr
      intro j h1 h2
      obtain ⟨y,hy,hj⟩ := mem_biUnion.mp h2
      obtain ⟨yt,yn⟩ := mem_sdiff.mp hy
      have ne : slots x ≠ slots y := fun e => yn (mem_filter.mpr ⟨yt,e⟩)
      exact disjoint_left.mp ((same x y).resolve_left ne) h1 hj
    have le : slots x ∪ used95 slots R ⊆ used95 slots T := by
      intro j hj
      rcases mem_union.mp hj with hj|hj
      · exact mem_biUnion.mpr ⟨x,hx,hj⟩
      obtain ⟨y,hy,hj⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨y,rr.1 hy,hj⟩
    have cap := Nat.mul_le_mul_right m (card_le_card le)
    rw [card_union_of_disjoint dr,Nat.add_mul] at cap
    have ct : R.card+B.card=T.card := card_sdiff_add_card_eq_card bsub
    by_cases ex : R.Nonempty
    · have cr := ih _ rr ex
      omega
    rw [not_nonempty_iff_eq_empty.mp ex,card_empty] at ct
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem supply (slots : J → Finset I)
    (hp : m+2≤ i₁) (hq : m+2≤ i₂) (hd : d+5≤m+2) (he : e+5≤m+2)
    (hs : s≤K) (vol : K*(m+2)≤ i₁*(d+1)+i₂*(e+1)+s+Fintype.card J)
    (space : ∀ B : Finset J, B.Nonempty → B.card+s≤(used95 slots B).card*(m+2)) :
    Cond95 i₁ d i₂ e K m s 0 slots := by
  intro T
  by_cases zero : T=∅
  · have u := bonus222 hp hq hd he hs
    have h : used95 slots T=∅ := by simp [zero,used95]
    rw [h,card_empty,Nat.sub_zero,zero,card_empty,Nat.sub_zero,H91]
    omega
  have h := space T (nonempty_iff_ne_empty.mpr zero)
  have t := rank222 hp hq (d:=d) (e:=e) (by omega) (by omega) (K-(used95 slots T).card)
  rw [Nat.sub_mul] at t
  unfold H91 gain91
  rw [Nat.sub_mul]
  omega

variable (u : Plan a) (g : Fin a)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem room_cost (bound : ∀ k t, t≠2 →
    u.n k t+s≤(u.n k t-2*u.D)*m) (T : Finset (u.Ord g)) (ht : T.Nonempty) :
    T.card+s≤(used95 (u.room g) T).card*m := by
  refine union_cost (u.room g) ?_ ?_ T ht
  · intro x y
    by_cases e : u.blk x.val=u.blk y.val ∧ u.tag x.val=u.tag y.val
    · left
      simp only [room,e.1,e.2]
    right
    refine disjoint_left.mpr fun j hx hy => ?_
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    exact e ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  intro x B hb
  have cost := bound (u.blk x.val) (u.tag x.val) x.property.2.1
  have size := u.roomSize g x
  have pos : 0<(u.room g x).card := by
    by_contra! zero
    have n : 0<u.n (u.blk x.val) (u.tag x.val) :=
      lt_of_le_of_lt (Nat.zero_le _) x.val.2.2.isLt
    rw [show u.n (u.blk x.val) (u.tag x.val)-2*u.D=0 by omega,Nat.zero_mul] at cost
    omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  have eq (y : ↥B) : u.blk y.val.val=u.blk x.val ∧ u.tag y.val.val=u.tag x.val := by
    have w : j∈u.room g y.val := (hb y.val y.property) ▸ hj
    have a := (mem_filter.mp w).2
    have b := (mem_filter.mp hj).2
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  let f : ↥B → Fin (u.n (u.blk x.val) (u.tag x.val)) := fun y => ⟨u.num y.val.val, by
    rw [←(eq y).1,←(eq y).2]
    exact y.val.val.2.2.isLt⟩
  have inj : Function.Injective f := by
    intro y z e
    exact Subtype.ext (Subtype.ext (u.extP ((eq y).1.trans (eq z).1.symm)
      ((eq y).2.trans (eq z).2.symm) (congrArg Fin.val e)))
  have v := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at v
  exact (Nat.add_le_add_right v s).trans (cost.trans (Nat.mul_le_mul_right m size))
end
end RectangularH3.U2Jan.Compact.Plan

open RectangularH3
open Finset RectangularH3.DuetU2
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r m:ℕ}
namespace Plan
variable (u:Plan a)
open scoped Classical
variable {i j g:Fin a} {s:ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
structure ClassCell (u:Plan a) (b c r:ℕ) (i j g:Fin a) (K m:ℕ):Prop where
  first:send i 0=g
  second:send j 1=g
  diff:i≠j
  len:b=u.M g+K
  height:c=u.M g+u.M (prev59 g)+(m+2)
  hd:u.h i+5≤m+2
  he:u.h j+5≤m+2
  hp:m+2≤u.n i 0
  hq:m+2≤u.n j 1
  low:a+2*u.D≤K
  vol:K*(m+2)+(u.M g+u.M (prev59 g))+u.v i≤
    r+u.n i 0*u.h i+u.h i+u.n j 1*u.h j+u.v j
  space:∀k t,t≠2→ u.n k t+(a+2*u.D)≤(u.n k t-2*u.D)*(m+2)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem readyClass {K:ℕ} (size:Fintype.card u.Point=r) (h:ClassCell u b c r i j g K m):
    Ready204 b c u.blk next59 A B u.tag u.pt u.p u.q u.toG (Slot218.vec ∘ u.frame) g:=by
  have loc:=u.local221 h.first h.second h.diff m
  have nd:=u.nodes h.first h.second h.diff
  have z:=u.locate nd h.first h.second h.diff
  have hp:=h.hp
  have hq:=h.hq
  have hd:=h.hd
  have he:=h.he
  have cnt:u.numT i j g≤a+2*u.D:=by
    have :=skyLe g
    have :=u.last i
    have :=u.last j
    have :=u.first j
    unfold numT
    omega
  refine loc.ready _ z h.len (by rw [u.dropped];exact h.height)
    (u.basis g) (by omega) (by omega) ?_
  refine supply _ hp hq hd he (cnt.trans h.low) ?_ ?_
  · have pt:=u.points h.first h.second
    have vol:=h.vol
    have fst:=u.first i
    unfold numT
    rw [Nat.mul_succ (u.n i 0),Nat.mul_succ (u.n j 1)]
    omega
  intro T ht
  refine u.room_cost g ?_ T ht
  intro k t ne
  exact (Nat.add_le_add_left cnt _).trans (h.space k t ne)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem gridClass (size:Fintype.card u.Point=r)
    (wide:∀g,b+u.h g=u.M g+u.M (next59 g))
    (cell:∀g,∃i j K m,ClassCell u b c r i j g K m):GridSpan a b c r:=by
  obtain ⟨d,h⟩:=(u.table wide).data
  refine finish204 size d h fun g=>?_
  obtain ⟨_,_,_,_,q⟩:=cell g
  exact u.readyClass size q

end Plan
end
end RectangularH3.U2Jan.Compact
end

/- U2CompactTest -/
section
namespace RectangularH3.U2Jan.Compact
noncomputable section
variable {a b c r D F : ℕ} {x : Fin a → ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def good (b c r D F : ℕ) (x : Fin a → ℕ) (i : Fin a) : Prop :=
  let j := prev59 i
  let g := A i
  let n := count59 r g + count59 r (prev59 g)
  let l := c-n
  let d := shared59 b r i
  let e := shared59 b r j
  let k := b-count59 r g
  b+d=count59 r i+count59 r (next59 i) ∧ d≤D ∧
  F+1≤x i ∧ x i+F≤count59 r i ∧
  a+2*D+count59 r g≤b ∧ d+5≤l ∧ e+5≤l ∧
  l+x i≤count59 r i ∧ l+1≤x j ∧ F+(a+2*D)≤(F-2*D)*l ∧
  k*l+n+x i*d≤r+count59 r i*d+x j*e

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Test (b c r D F : ℕ) (x : Fin a → ℕ) :=
  5≤a ∧ a≤8 ∧ 2*D≤F ∧ ∀ i, good b c r D F x i
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
instance (b c r D F : ℕ) (x : Fin a → ℕ) : Decidable (Test b c r D F x) := by
  unfold Test good;infer_instance

variable (h : Test b c r D F x)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def realize (h : Test b c r D F x) : Plan a where
  lo := h.1
  hi := h.2.1
  D := D
  n i t := if t=0 then count59 r i-x i else if t=1 then x i-1 else 1
  h := shared59 b r
  v := shared59 b r
  one _ := rfl
  plenty := by
    intro i t ht
    have f := h.2.2.1
    obtain ⟨_,_,lo,hi,_⟩ := h.2.2.2 i
    split_ifs <;> omega
  first _ := le_rfl
  last i := (h.2.2.2 i).2.1
  allB _ := rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem counts (i : Fin a) : ((realize h)).M i=count59 r i := by
  obtain ⟨_,_,lo,hi,_⟩ := h.2.2.2 i
  change count59 r i-x i+(x i-1)+1=count59 r i
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem size : Fintype.card ((realize h)).Point = r := by
  rw [Plan.total]
  exact (Finset.sum_congr rfl (fun i _ => counts h i)).trans (counts59 (by have := h.1;omega) _)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wide (i : Fin a) : b+((realize h)).h i=((realize h)).M i+((realize h)).M (next59 i) := by
  rw [counts,counts]
  exact (h.2.2.2 i).1
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem plenty (i : Fin a) (t : Fin 3) (ne : t≠2) : F≤((realize h)).n i t := by
  obtain ⟨_,_,lo,hi,_⟩ := h.2.2.2 i
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
  · change F≤count59 r i-x i;omega
  change F≤x i-1;omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cell (i : Fin a) :
    let g := A i
    let l := c-(count59 r g+count59 r (prev59 g))
    ((realize h)).ClassCell b c r i (prev59 i) g (b-count59 r g) (l-2) := by
  have ha := h.1
  let g := A i
  let j := prev59 i
  let l := c-(count59 r g+count59 r (prev59 g))
  obtain ⟨_,_,lo,hi,bk,hd,he,lef,rig,sp,vol⟩ := h.2.2.2 i
  have e : l-2+2=l := by unfold l g;omega
  change ((realize h)).ClassCell b c r i j g _ (l-2)
  refine ⟨rfl,?_,Ne.symm (cycle59 (by omega) i).2.2.1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change next59 (next59 (next59 (prev59 i)))=A i
    rw [(cycle59 (by omega) i).2.1];rfl
  · rw [counts];unfold g;omega
  · rw [counts,counts,e];unfold l g;omega
  · rw [e];exact hd
  · rw [e];exact he
  · rw [e];change l≤count59 r i-x i; unfold l g;omega
  · rw [e];change l≤x j-1; unfold l g j;omega
  · change a+2*D≤b-count59 r g;unfold g;omega
  · rw [counts,counts,e]
    change (b-count59 r g)*l+(count59 r g+count59 r (prev59 g))+shared59 b r i≤
      r+(count59 r i-x i)*shared59 b r i+shared59 b r i+
        (x j-1)*shared59 b r j+shared59 b r j
    rw [Nat.sub_mul (count59 r i),Nat.sub_mul (x j),Nat.one_mul]
    unfold l g j;omega
  intro k w ne
  rw [e]
  have a0 := h.2.2.1
  have b0 := plenty h k w ne
  have c0 := Nat.mul_le_mul_left (((realize h)).n k w-F) (show 1≤l by unfold l g;omega)
  rw [Nat.mul_one] at c0
  change ((realize h)).n k w+(a+2*D)≤(((realize h)).n k w-2*D)*l
  rw [show ((realize h)).n k w-2*D=(((realize h)).n k w-F)+(F-2*D) by omega,Nat.add_mul]
  unfold l g at *
  omega

include h in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem grid : GridSpan a b c r := by
  refine ((realize h)).gridClass (size h) (wide h) (fun g => ?_)
  have ha := h.1
  have e : A (prev59 (prev59 g))=g := by
    rw [A,(cycle59 (by omega) (prev59 g)).2.1,(cycle59 (by omega) g).2.1]
  have t := cell h (prev59 (prev59 g))
  dsimp only at t
  rw [e] at t
  exact ⟨_,_,_,_,t⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem checked (h : Test b c (CertificateScope.rank a b c) D F x) :
    GridSpan a b c (expected a b c) := by
  rw [←Room.rank_eq h.1]
  exact grid h
end
end RectangularH3.U2Jan.Compact
end

/- U2CompactEqual -/
section
namespace RectangularH3.U2Jan.Compact
variable {a b c r m D l F : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem flat (ha : 0<a) (m : ℕ) (i : Fin a) : count59 (a*m) i=m := by
  unfold count59 dist59
  rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_right_comm _ a,Nat.mul_right_comm i.val a,
    Nat.mul_div_cancel _ ha,Nat.mul_div_cancel _ ha,Nat.succ_mul]
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem flat_vol (lo : 5≤a) (m0 : a*m=CertificateScope.rank a b c)
    (md : b+D=2*m) (ht : c=2*m+l) :
    (b-m)*l+(m+m)≤a*m+m*D := by
  have hh := Room.slack lo m0
  have v : b*c+2*m≤m*(a+b+c) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<a by omega)
    rw [Nat.mul_add a,←Nat.mul_assoc a b c,Nat.mul_left_comm a 2,←Nat.mul_assoc a m]
    omega
  rw [Nat.sub_mul]
  have w : b*l+(m+m)≤a*m+m*D+m*l := by
    have f := congrArg (fun z => m*z) md
    rw [ht] at v
    nlinarith only [v,f]
  have u : m+m≤a*m+m*D := by
    have g := Nat.mul_le_mul_right m lo
    omega
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem equal (lo : 5≤a) (up : a≤8) (m0 : a*m=CertificateScope.rank a b c)
    (md : b+D=2*m) (ht : c=2*m+l) (low : a+2*D+m≤b)
    (tall : D+5≤l) (small : l≤F) (cap : 2*F+1≤m)
    (wide : 2*D≤F) (room : F+(a+2*D)≤(F-2*D)*l) :
    GridSpan a b c (expected a b c) := by
  rw [←Room.rank_eq lo,←m0]
  refine grid (D:=D) (F:=F) (x:=fun _ : Fin a => F+1) ⟨lo,up,wide,fun i => ?_⟩
  have pos : 0<a := by omega
  have eq (i : Fin a) : shared59 b (a*m) i=D := by
    rw [shared59,flat pos,flat pos];omega
  have vol := flat_vol lo m0 md ht
  unfold good
  simp only [eq,flat pos,show c-(m+m)=l by omega]
  omega

end RectangularH3.U2Jan.Compact
end

/- U2CompactCone -/
section
namespace RectangularH3.U2Jan.Compact
open CentralRate
variable {a b c t m D L : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem rates (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (low : b≤7*t) (high : 10*t≤3*b)
    (hl : L+2=a+b) (rk : a*m=CertificateScope.rank a b (L+t)) (dd : D=2*m-b) :
    b+D=2*m ∧ t<3*(D+2) ∧ 23*D≤3*b+9 ∧ 2*D+6≤t := by
  have rank : a*m=(a*b*(L+t)+(2*L+t-1))/(2*L+t) := by
    rw [rk,CertificateScope.rank,show a+b-2=L by omega,show L+(L+t)=2*L+t by omega]
  have ms : m=a*m/a := (Nat.mul_div_cancel_left _ (by omega)).symm
  obtain ⟨hm,dn,du,dt⟩ := removeFloors lo hb hl up (by omega) (by omega) rank ms
  rw [←dd] at dn du dt
  have d0 : t<3*(D+2) := by
    have k := Nat.mul_le_mul_left (D+2) (show 2*L+t≤3*b by omega)
    rw [Nat.mul_left_comm (D+2) 3,Nat.mul_comm (D+2) b] at k
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [Nat.mul_left_comm b 3]
    omega
  have d1 : 23*D≤3*b+9 := by
    have k := Nat.mul_le_mul_left b (show 23*t≤3*(2*L+t) by omega)
    rw [Nat.mul_left_comm b 23,Nat.mul_left_comm b 3] at k
    have z : 5*(23*D)<15*b+46 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2*L+t)
      rw [Nat.add_mul,Nat.mul_assoc 5,Nat.mul_assoc 23,Nat.mul_assoc 15]
      omega
    omega
  have d2 : 2*D+6≤t := by
    have k := Nat.mul_le_mul_right t (show 15*b≤7*(2*L+t) by omega)
    rw [Nat.mul_assoc 15,Nat.mul_assoc 7,Nat.mul_comm (2*L+t) t] at k
    have z : 15*(5*D)<35*t+30 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2*L+t)
      rw [Nat.add_mul,Nat.mul_assoc 15,Nat.mul_assoc 5,Nat.mul_assoc 35]
      omega
    omega
  exact ⟨by omega,d0,d1,d2⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem divisible (lo : 5≤a) (up : a≤8) (hb : 2001≤b)
    (low : b≤7*t) (high : 10*t≤3*b) (hc : c=a+b-2+t)
    (dv : a ∣ expected a b c) : GridSpan a b c (expected a b c) := by
  rw [←Room.rank_eq lo] at dv
  obtain ⟨m,hm⟩ := dv
  let L := a+b-2
  let D := 2*m-b
  let F := (m-1)/2
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := hc
  obtain ⟨dd,bd,du,dt⟩ := rates lo up hb low high hl (m:=m) (by rw [←cc,hm]) (show D=_ from rfl)
  have f0 : 2*F≤m-1 ∧ m-1<2*F+2 := by unfold F;omega
  refine equal (D:=D) (F:=F) (l:=c-2*m) lo up hm.symm dd (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_
  have e := Nat.mul_le_mul_right (c-2*m) (show 10≤F-2*D by omega)
  omega
end RectangularH3.U2Jan.Compact
end

/- U2CompactSlack -/
section
namespace RectangularH3.U2Jan.Compact
open CentralRate CentralPlan CentralRounding CentralCycle
variable {a b c t m D F L r s i z : ℕ} {T : Table}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def shifted (T : Table) (z i : ℕ) := q T z i + 1

/- Rounding a cyclic transfer up by one block costs at most d_i.
    Its predecessor always contributes at least one unit. -/
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem cover (h : Shape T a m D) (hi : i<a) (pos : 0<D) (fuel : D+1≤T.sigma i)
    (z : ℕ) :
    T.K i*T.l i + shifted T z i*T.d i ≤
      T.N i + T.M i*T.d i + shifted T z (T.prev i)*T.d (T.prev i) := by
  have cost (j : ℕ) (hj : j<a) :
      T.C j+z+1≤shifted T z j*T.d j ∧ shifted T z j*T.d j≤T.C j+z+T.d j := by
    have e := Nat.div_add_mod (T.C j+z) (T.d j)
    have v := Nat.mod_lt (T.C j+z) (pos.trans_le (h.source _ hj).2.2.1)
    rw [shifted,q,Nat.succ_mul,Nat.mul_comm _ (T.d j)]
    omega
  have k := h.balance i hi
  have x := (cost i hi).2
  have y := (cost (T.prev i) (h.prev i hi)).1
  have d := (h.source i hi).2.2.2
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem bands (h : Shape T a m D) (hi : i<a) (pos : 0<D)
    (w : T.C i+F*(2*D+2)<m*D) :
    F+1 ≤ shifted T (Room.base D F) i ∧ shifted T (Room.base D F) i+F≤T.M i := by
  obtain ⟨mi,_,di,ds⟩ := h.source i hi
  have p := pos.trans_le di
  have lo : F≤q T (Room.base D F) i := by
    rw [q,Nat.le_div_iff_mul_le p]
    exact (Nat.mul_le_mul_left F ds).trans (Nat.le_add_left _ _)
  have up : q T (Room.base D F) i < m-F := by
    rw [q,Nat.div_lt_iff_lt_mul p]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (m-F) di)
    rw [show 2*D+2=D+2+D by omega,Nat.mul_add] at w
    rw [Nat.sub_mul]
    unfold Room.base
    omega
  unfold shifted
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem enough (h : Params a b c t r s m D)
    (d0 : 130≤D) (dt : 2*D+6≤t) (bd : t<3*(D+2))
    (abs : b≤7*t) (du : 23*D≤3*b+9) (ff : F=19*m/40)
    (reserve : a*(D+1)≤s) :
    Test b c r (D+2) F (fun i : Fin a => shifted (tab a b c t r s m D) (Room.base D F) i.val) := by
  let T := tab a b c t r s m D
  have ha := h.lo
  have hu := h.up
  have hp : 0<a := by omega
  have hb := h.hb
  have cc := h.cc
  have md := h.dd
  have pr : 10≤F-2*(D+2) := by omega
  have pay : 5*m+F*(2*D+2)<m*D := by
    have w := Nat.mul_le_mul_right (2*D+2) (show 40*F≤19*m by omega)
    have z := Nat.mul_le_mul_left m d0
    rw [Nat.mul_assoc 40,Nat.mul_assoc 19,Nat.mul_add m,Nat.mul_left_comm m 2,
      Nat.mul_comm m 2] at w
    rw [Nat.mul_comm m 130] at z
    omega
  have W := raw h
  have bw (i : ℕ) (hi : i<a) : T.C i+F*(2*D+2)<m*D := by
    have p : 8*T.C i≤7*(2*b+t+4)+32 := W.width i hi
    omega
  refine ⟨ha,hu,by omega,fun i => ?_⟩
  have n (k : ℕ) : m≤M a r k ∧ M a r k≤m+1 := by
    rw [h.size];exact CentralRounding.range hp _ _
  have v := n i.val
  have w := n (i.val+1)
  have y := n (i.val+2)
  have di (k : Fin a) : shared59 b r k=T.d k.val := by
    rw [shared59,Room.nextM hp];rfl
  have hl : c-2*(m+1)≤T.l i.val ∧ T.l i.val≤F := by
    dsimp only [T,tab];omega
  have dk := (W.source i.val i.isLt).2.2.2
  have ek := (W.source (prev59 i).val (prev59 i).isLt).2.2.2
  have xi := bands W.toShape i.isLt (by omega) (bw i.val i.isLt)
  have xj := bands W.toShape (prev59 i).isLt (by omega) (bw _ (prev59 i).isLt)
  have fuel : D+1≤T.sigma i.val := by
    have e : D+1≤s/a := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm];exact reserve)
    exact e.trans (CentralRounding.range hp _ _).1
  have budget := cover W.toShape i.isLt (by omega) fuel (Room.base D F)
  have zz : T.N i.val + (M a r (i.val+1)+M a r (i.val+2))=r := (others ha h.size (i.val+1)).1
  have eq : T.prev i.val=(prev59 i).val := rfl
  change T.K i.val*T.l i.val + shifted T (Room.base D F) i.val*T.d i.val ≤
    T.N i.val + T.M i.val*T.d i.val + shifted T (Room.base D F) (T.prev i.val)*T.d (T.prev i.val) at budget
  rw [eq] at budget
  have sum : b+T.d i.val=count59 r i+count59 r (next59 i) := by
    rw [Room.nextM hp]
    change b+(M a r i.val+M a r (i.val+1)-b)=M a r i.val+M a r (i.val+1)
    omega
  have extra := Nat.mul_le_mul_right (T.l i.val) pr
  have n0 : T.M i.val=count59 r i := rfl
  change T.d i.val≤D+2 at dk
  change T.d (prev59 i).val≤D+2 at ek
  change F+1 ≤ shifted T _ i.val ∧ shifted T _ i.val+F≤T.M i.val at xi
  change F+1 ≤ shifted T _ (prev59 i).val ∧ _ at xj
  unfold good
  dsimp only
  rw [di,di]
  refine ⟨sum,dk,xi.1,xi.2,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [A,(cycle59 (by omega) (next59 i)).1,Room.twice hp,Room.nextM hp,Nat.add_comm (M a r (i.val+2)) (M a r (i.val+1)),←n0]
    dsimp only [T,tab] at *
    omega

end RectangularH3.U2Jan.Compact
end

/- U2CompactStrip -/
section
namespace RectangularH3.U2Jan.Compact
open CentralRate CentralCycle CentralRounding
variable {a b c t m D L r : ℕ}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem ratesAll (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (low : b≤7*t) (high : 10*t≤3*b)
    (hl : L+2=a+b) (rk : r=CertificateScope.rank a b (L+t)) (ms : m=r/a) (dd : D=2*m-b) :
    b+D=2*m ∧ t<3*(D+2) ∧ 23*D≤3*b+9 ∧ 2*D+6≤t := by
  have rank : r=(a*b*(L+t)+(2*L+t-1))/(2*L+t) := by
    rw [rk,CertificateScope.rank,show a+b-2=L by omega,show L+(L+t)=2*L+t by omega]
  obtain ⟨hm,dn,du,dt⟩ := removeFloors lo hb hl up (by omega) (by omega) rank ms
  rw [←dd] at dn du dt
  have d0 : t<3*(D+2) := by
    have k := Nat.mul_le_mul_left (D+2) (show 2*L+t≤3*b by omega)
    rw [Nat.mul_left_comm (D+2) 3,Nat.mul_comm (D+2) b] at k
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [Nat.mul_left_comm b 3]
    omega
  have d1 : 23*D≤3*b+9 := by
    have k := Nat.mul_le_mul_left b (show 23*t≤3*(2*L+t) by omega)
    rw [Nat.mul_left_comm b 23,Nat.mul_left_comm b 3] at k
    have z : 5*(23*D)<15*b+46 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2*L+t)
      rw [Nat.add_mul,Nat.mul_assoc 5,Nat.mul_assoc 23,Nat.mul_assoc 15]
      omega
    omega
  have d2 : 2*D+6≤t := by
    have k := Nat.mul_le_mul_right t (show 15*b≤7*(2*L+t) by omega)
    rw [Nat.mul_assoc 15,Nat.mul_assoc 7,Nat.mul_comm (2*L+t) t] at k
    have z : 15*(5*D)<35*t+30 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2*L+t)
      rw [Nat.add_mul,Nat.mul_assoc 15,Nat.mul_assoc 5,Nat.mul_assoc 35]
      omega
    omega
  exact ⟨by omega,d0,d1,d2⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
def Ample (a b c : ℕ) :=
  let R := expected a b c
  a*(2*(R/a)-b+1) ≤ R*(a+b-2+c)-a*b*c

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem strip (lo : 5≤a) (up : a≤8) (hb : 6000≤b) (low : b≤7*t) (high : 10*t≤3*b)
    (hc : c=a+b-2+t) (fuel : Ample a b c) : GridSpan a b c (expected a b c) := by
  let L := a+b-2
  let R := CertificateScope.rank a b c
  let m := R/a
  let D := 2*m-b
  let s := R*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := hc
  have rank : R=CertificateScope.rank a b (L+t) := by rw [←cc]
  obtain ⟨dd,bd,du,dt⟩ := ratesAll lo up (by omega) low high hl rank (show m=R/a from rfl)
    (show D=2*m-b from rfl)
  have rk : R=(a*b*c+(L+c-1))/(L+c) := rfl
  obtain ⟨deficit,bound,ss⟩ := CentralRounding.rounded lo (by omega) hl rk rfl (show s=_ from rfl)
  have h : Params a b c t R s m D := ⟨lo,up,by omega,rfl,dd,by omega,by omega,
    by omega,ss,by omega,deficit,by omega⟩
  unfold Ample at fuel
  rw [←Room.rank_eq lo] at fuel ⊢
  exact grid (enough h (by omega) dt bd low du rfl fuel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem combined (lo : 5≤a) (up : a≤8) (hb : 6000≤b) (low : b≤7*t) (high : 10*t≤3*b)
    (hc : c=a+b-2+t) (h : a ∣ expected a b c ∨ Ample a b c) :
    GridSpan a b c (expected a b c) :=
  h.elim (divisible lo up (by omega) low high hc) (strip lo up hb low high hc)
end RectangularH3.U2Jan.Compact
end

/- U2Wide -/
section
namespace RectangularH3.U2Jan.Compact
open CentralRate CentralPlan CentralRounding CentralCycle
variable {a b c t m D F L r s i z : ℕ} {T : Table}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem more (h : Params a b c t r s m D)
    (d0 : 90≤D) (dt : 2*D+6≤t) (bd : t<3*(D+2))
    (_abs : b≤7*t) (du : 7*D+120≤b) (ff : F=2*D+16)
    (reserve : a*(D+1)≤s) :
    Test b c r (D+2) F (fun i : Fin a => shifted (tab a b c t r s m D) (Room.base D F) i.val) := by
  let T := tab a b c t r s m D
  have ha := h.lo
  have hu := h.up
  have hp : 0<a := by omega
  have hb := h.hb
  have cc := h.cc
  have md := h.dd
  have pr : 10≤F-2*(D+2) := by omega
  have pay : 5*m+F*(2*D+2)<m*D := by
    have w := Nat.mul_le_mul_right (D-5) (show 4*D+60 ≤ m by omega)
    have lhs : (4*D+60)*(D-5)+(4*D+60)*5=(4*D+60)*D := by
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 5≤D)]
    have rhs : m*(D-5)+m*5=m*D := by
      rw [←Nat.mul_add,Nat.sub_add_cancel (by omega : 5≤D)]
    rw [ff]
    nlinarith only [w,d0,lhs,rhs]
  have W := raw h
  have bw (i : ℕ) (hi : i<a) : T.C i+F*(2*D+2)<m*D := by
    have p : 8*T.C i≤7*(2*b+t+4)+32 := W.width i hi
    omega
  refine ⟨ha,hu,by omega,fun i => ?_⟩
  have n (k : ℕ) : m≤M a r k ∧ M a r k≤m+1 := by
    rw [h.size];exact CentralRounding.range hp _ _
  have v := n i.val
  have w := n (i.val+1)
  have y := n (i.val+2)
  have di (k : Fin a) : shared59 b r k=T.d k.val := by
    rw [shared59,Room.nextM hp];rfl
  have hl : c-2*(m+1)≤T.l i.val ∧ T.l i.val≤F := by
    dsimp only [T,tab];omega
  have dk := (W.source i.val i.isLt).2.2.2
  have ek := (W.source (prev59 i).val (prev59 i).isLt).2.2.2
  have xi := bands W.toShape i.isLt (by omega) (bw i.val i.isLt)
  have xj := bands W.toShape (prev59 i).isLt (by omega) (bw _ (prev59 i).isLt)
  have fuel : D+1≤T.sigma i.val := by
    have e : D+1≤s/a := (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm];exact reserve)
    exact e.trans (CentralRounding.range hp _ _).1
  have budget := cover W.toShape i.isLt (by omega) fuel (Room.base D F)
  have zz : T.N i.val + (M a r (i.val+1)+M a r (i.val+2))=r := (others ha h.size (i.val+1)).1
  have eq : T.prev i.val=(prev59 i).val := rfl
  change T.K i.val*T.l i.val + shifted T (Room.base D F) i.val*T.d i.val ≤
    T.N i.val + T.M i.val*T.d i.val + shifted T (Room.base D F) (T.prev i.val)*T.d (T.prev i.val) at budget
  rw [eq] at budget
  have sum : b+T.d i.val=count59 r i+count59 r (next59 i) := by
    rw [Room.nextM hp]
    change b+(M a r i.val+M a r (i.val+1)-b)=M a r i.val+M a r (i.val+1)
    omega
  have extra := Nat.mul_le_mul_right (T.l i.val) pr
  have n0 : T.M i.val=count59 r i := rfl
  change T.d i.val≤D+2 at dk
  change T.d (prev59 i).val≤D+2 at ek
  change F+1 ≤ shifted T _ i.val ∧ shifted T _ i.val+F≤T.M i.val at xi
  change F+1 ≤ shifted T _ (prev59 i).val ∧ _ at xj
  unfold good
  dsimp only
  rw [di,di]
  refine ⟨sum,dk,xi.1,xi.2,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [A,(cycle59 (by omega) (next59 i)).1,Room.twice hp,Room.nextM hp,Nat.add_comm (M a r (i.val+2)) (M a r (i.val+1)),←n0]
    dsimp only [T,tab] at *
    omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem widerRates (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (low : b≤7*t) (high : 3*t+150≤b)
    (hl : L+2=a+b) (rk : r=CertificateScope.rank a b (L+t)) (ms : m=r/a) (dd : D=2*m-b) :
    b+D=2*m ∧ t<3*(D+2) ∧ 7*D+120≤b ∧ 2*D+6≤t := by
  have rank : r=(a*b*(L+t)+(2*L+t-1))/(2*L+t) := by
    rw [rk,CertificateScope.rank,show a+b-2=L by omega,show L+(L+t)=2*L+t by omega]
  obtain ⟨hm,dn,du,dt⟩ := removeFloors lo hb hl up (by omega) (by omega) rank ms
  rw [←dd] at dn du dt
  have d0 : t<3*(D+2) := by
    have k := Nat.mul_le_mul_left (D+2) (show 2*L+t≤3*b by omega)
    rw [Nat.mul_left_comm (D+2) 3,Nat.mul_comm (D+2) b] at k
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    rw [Nat.mul_left_comm b 3]
    omega
  have d1 : 7*D+120≤b := by
    have k := Nat.mul_le_mul_left b (show 7*t+300≤2*L+t by omega)
    have v := Nat.mul_le_mul_left 615 (show 2*L+t≤2*b+b/3+12 by omega)
    have z : (5*(7*D+120))*(2*L+t) ≤ (5*b)*(2*L+t) := by
      rw [Nat.mul_assoc,Nat.mul_assoc 5 b,Nat.add_mul,Nat.mul_assoc 7]
      rw [Nat.mul_add,Nat.mul_left_comm b 7,Nat.mul_comm b 300] at k
      omega
    have hz := Nat.le_of_mul_le_mul_right z (show 0<2*L+t by omega)
    omega
  have d2 : 2*D+6≤t := by
    have k := Nat.mul_le_mul_right t (show 15*b≤7*(2*L+t) by omega)
    rw [Nat.mul_assoc 15,Nat.mul_assoc 7,Nat.mul_comm (2*L+t) t] at k
    have z : 15*(5*D)<35*t+30 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2*L+t)
      rw [Nat.add_mul,Nat.mul_assoc 15,Nat.mul_assoc 5,Nat.mul_assoc 35]
      omega
    omega
  exact ⟨by omega,d0,d1,d2⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem larger (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (low : b≤7*t) (high : 3*t+150≤b)
    (hc : c=a+b-2+t) (fuel : Ample a b c) : GridSpan a b c (expected a b c) := by
  let L := a+b-2
  let R := CertificateScope.rank a b c
  let m := R/a
  let D := 2*m-b
  let s := R*(L+c)-a*b*c
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := hc
  have rank : R=CertificateScope.rank a b (L+t) := by rw [←cc]
  obtain ⟨dd,bd,du,dt⟩ := widerRates lo up (by omega) low high hl rank (show m=R/a from rfl)
    (show D=2*m-b from rfl)
  have rk : R=(a*b*c+(L+c-1))/(L+c) := rfl
  obtain ⟨deficit,bound,ss⟩ := CentralRounding.rounded lo (by omega) hl rk rfl (show s=_ from rfl)
  have h : Params a b c t R s m D := ⟨lo,up,by omega,rfl,dd,by omega,by omega,
    by omega,ss,by omega,deficit,by omega⟩
  unfold Ample at fuel
  rw [←Room.rank_eq lo] at fuel ⊢
  exact grid (more h (by omega) dt bd low du rfl fuel)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem largerDiv (lo : 5≤a) (up : a≤8) (hb : 2001≤b)
    (low : b≤7*t) (high : 3*t+150≤b) (hc : c=a+b-2+t)
    (dv : a ∣ expected a b c) : GridSpan a b c (expected a b c) := by
  rw [←Room.rank_eq lo] at dv
  obtain ⟨m,hm⟩ := dv
  let L := a+b-2
  let D := 2*m-b
  let F := (m-1)/2
  have hl : L+2=a+b := by unfold L;omega
  have cc : c=L+t := hc
  obtain ⟨dd,bd,du,dt⟩ := widerRates lo up hb low high hl
    (m:=m) (r:=a*m) (by rw [←cc,hm]) (Nat.mul_div_cancel_left _ (by omega)).symm (show D=_ from rfl)
  have f0 : 2*F≤m-1 ∧ m-1<2*F+2 := by unfold F;omega
  refine equal (D:=D) (F:=F) (l:=c-2*m) lo up hm.symm dd (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ?_
  have e := Nat.mul_le_mul_right (c-2*m) (show 10≤F-2*D by omega)
  omega

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 50000 in
theorem wideStrip (lo : 5≤a) (up : a≤8) (hb : 2001≤b) (low : b≤7*t) (high : 3*t+150≤b)
    (hc : c=a+b-2+t) (h : a ∣ expected a b c ∨ Ample a b c) :
    GridSpan a b c (expected a b c) :=
  h.elim (largerDiv lo up hb low high hc) (larger lo up hb low high hc)
end RectangularH3.U2Jan.Compact
end

open RectangularH3 RectangularH3.U2Jan
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R3_H2_R1.H1 := by
  intro a b c ha hab hbc htop r cond
  obtain ⟨lo,up,hb,edge,h⟩ := cond
  have cc : c=a+b-2+(c-(a+b-2)) := by omega
  change GridSpan a b c (expected a b c)
  rcases h with h|h|h
  · rcases h with ⟨big,l,u⟩|⟨big,l,u,w⟩
    · exact (congrArg (fun d => GridSpan a b d (expected a b d)) cc).mpr (Room.cone lo up big l u)
    · exact Compact.wideStrip lo up big l u cc w
  · obtain ⟨F,md,dt,pos,pay,wide,tall,short,low,space⟩ := h
    let D := 2*(r/a)-b
    have ok : Room.Conditions a b c (c-(a+b-2)) r (r/a) D F :=
      ⟨lo,up,hb,by omega,rfl,md,dt,pos,pay,wide,tall,short,low,space⟩
    exact Room.grid ok (Room.slack lo (Room.rank_eq lo).symm)
  · obtain ⟨D,F,x,bd,localData⟩ := h
    exact Compact.grid (a:=a) (b:=b) (c:=c) (r:=r) (D:=D) (F:=F) (x:=x)
      ⟨lo,up,bd,localData⟩
