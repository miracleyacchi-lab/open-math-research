import V24Flux
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
open RectangularH3.EarlyTransport46
namespace RectangularH3.V24Central
set_option maxHeartbeats 1500000

/-- X.3: either take z = 0, or exclude at most w bad residues per owner. -/
theorem offset {a A D g w m d₁ : ℕ} (d base : Fin a → ℕ)
    (low : ∀ i, D ≤ d i) (high : ∀ i, d i ≤ d₁) (pos : 0 < D)
    (bound : ∀ i, base i ≤ A)
    (room : 2*d₁+g ≤ m+w) (few : a*w < D)
    (quot : (A+(if w=0 then 0 else D-1))/D ≤ g) :
    ∃ z < D, ∀ i, (base i+z)/d i ≤ g ∧
      ((base i+z)%d i = 0 ∨ 2*d i + g + 1 ≤ m + (base i+z)%d i) := by
  have hz : ∃ z < D, (w=0 → z=0) ∧ ∀ i, (base i+z)%d i=0 ∨ w < (base i+z)%d i := by
    by_cases e : w=0
    · exact ⟨0,pos,fun _ => rfl,fun i => by omega⟩
    have sm : ∑ _i : Fin a, w < D := by simpa using few
    obtain ⟨z,l,h⟩ := x3_common_offset0031 base d (fun _ => w) low sm
    exact ⟨z,l,fun t => False.elim (e t),h⟩
  obtain ⟨z,l,e,ok⟩ := hz
  refine ⟨z,l,fun i => ⟨?_,?_⟩⟩
  · have x := bound i
    have u := low i
    have y := (Nat.div_lt_iff_lt_mul pos).mp (show (A+(if w=0 then 0 else D-1))/D < g+1 by omega)
    have := Nat.mul_le_mul_left (g+1) u
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega : 0<d i)]
    change base i+z < (g+1)*d i
    split at y <;> omega
  · have := high i
    rcases ok i with h|h
    · exact Or.inl h
    · exact Or.inr (by omega)

/-- X.1, X.2: the loss allowed by the exceptional owner is at most g+1 directions. -/
theorem reserve {a m D g K d M q r l l₁ δ : ℕ} (ha : 4 ≤ a)
    (mh : M ≤ m+1)
    (mK : m ≤ K+D+1) (dk : d+K ≤ M+1)
    (rd : r<d) (qg : q≤g) (ll : l≤l₁)
    (bulk : (a-3)*K+(D+2)≤δ)
    (extra : m+1+(g+1)*l₁≤δ) :
    let e := if r=0 then 0 else 1
    let p := M-q-e
    let v := if r=0 then d else r
    (a-4)*K+p ≤ δ ∧ (0<r → p+(K-min K (p-(d-v)))*l≤δ) ∧ (a-3)*K≤δ := by
  intro e p v

  have pp : p≤m+1 := by unfold p; omega
  have eq : (a-3)*K = (a-4)*K+K := by rw [show a-3=a-4+1 by omega, Nat.succ_mul]
  refine ⟨by omega,?_,by omega⟩
  intro rp
  have ep1 : e=1 := if_neg (by omega)
  have vp : v=r := if_neg (by omega)
  have y : K-min K (p-(d-v)) ≤ g+1 := by
    unfold p
    omega
  have := Nat.mul_le_mul y ll
  omega
end RectangularH3.V24Central
