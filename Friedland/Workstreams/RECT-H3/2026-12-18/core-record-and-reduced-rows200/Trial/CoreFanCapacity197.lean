import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases

/-! Exact finite endpoints plus monotonicity for the unbounded reserve
capacities in CORE_FANS §3. Each shape proves inequalities for arbitrary
admissible larger axes, not only the minimum example. -/
namespace RectangularH3.FortyEight.SmallWide

inductive ReserveShape197
  | upper (q : Fin 6)
  | lower (q : Fin 5)
  | eightWide

structure ReserveParams197 where
  k : ℕ
  h : ℕ
  p : ℕ
  a₀ : ℕ
  b₀ : ℕ

def reserveParams197 : ReserveShape197 → ReserveParams197
  | .upper i =>
      let q := i.val+3
      ⟨q+2,q+1,2*q+1,max 9 (3*q-2),600⟩
  | .lower i =>
      let q := i.val+4
      let p := (![9,12,14,17,19] : Fin 5 → ℕ) i
      ⟨q+2,q,p,max 9 (3*q-2),600⟩
  | .eightWide => ⟨10,8,20,22,850⟩

def reserveEndpoint197 (P : ReserveParams197) : Prop :=
  P.p < P.a₀ ∧ 0<P.h ∧ P.k≤(P.b₀-P.k)/P.h ∧
    (P.a₀-1)*P.k≤(P.a₀-P.p)*((P.b₀-P.k)/P.h)

theorem reserveEndpoint_all197 (m : ReserveShape197) : reserveEndpoint197 (reserveParams197 m) := by
  unfold reserveEndpoint197
  cases m with
  | upper i => fin_cases i <;> decide
  | lower i => fin_cases i <;> decide
  | eightWide => decide

theorem reserveCapacity_mono197 (P : ReserveParams197) {a b : ℕ}
    (hP : reserveEndpoint197 P) (ha : P.a₀≤a) (hb : P.b₀≤b) :
    let T := (b-P.k)/P.h
    P.p<a ∧ P.k≤T ∧ (a-1)*P.k≤(a-P.p)*T ∧ T*P.h≤b-P.k := by
  rcases hP with ⟨hp,hh,hsmall,hcap⟩
  let T := (b-P.k)/P.h
  let T₀ := (P.b₀-P.k)/P.h
  have hT : T₀≤T := Nat.div_le_div_right (Nat.sub_le_sub_right hb _)
  have hk : P.k≤T := hsmall.trans hT
  have hcap' : (P.a₀-1)*P.k≤(P.a₀-P.p)*T :=
    hcap.trans (Nat.mul_le_mul_left _ hT)
  let d := a-P.a₀
  have hshift₁ : a-1=(P.a₀-1)+d := by dsimp [d]; omega
  have hshift₂ : a-P.p=(P.a₀-P.p)+d := by dsimp [d]; omega
  have hnew : (a-1)*P.k≤(a-P.p)*T := by
    rw [hshift₁,hshift₂,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add hcap' (Nat.mul_le_mul_left _ hk)
  exact ⟨hp.trans_le ha,hk,hnew,Nat.div_mul_le_self _ _⟩

theorem coreFan_reserveCapacity197 (m : ReserveShape197) {a b : ℕ}
    (ha : (reserveParams197 m).a₀≤a) (hb : (reserveParams197 m).b₀≤b) :
    let P := reserveParams197 m
    let T := (b-P.k)/P.h
    P.p<a ∧ P.k≤T ∧ (a-1)*P.k≤(a-P.p)*T ∧ T*P.h≤b-P.k :=
  reserveCapacity_mono197 _ (reserveEndpoint_all197 m) ha hb

#print axioms coreFan_reserveCapacity197
end RectangularH3.FortyEight.SmallWide
