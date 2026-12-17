import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.ModEq

/-! Arithmetic of the path in the residue tree of THIRD_GAP §2.
The permitted path and leaf attachments, Hall matching of the divisible
remainder, and realization in a tangent space are separate. -/
namespace RectangularH3.EarlyResidue47
open scoped BigOperators

def vertex (s t : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k % 2 = 0 then s (k/2) else t (k/2)

@[simp] theorem vertex_even (s t : ℕ → ℤ) (i : ℕ) :
    vertex s t (2*i) = s i := by
  rw [vertex, if_pos (by omega), show (2*i)/2=i by omega]

@[simp] theorem vertex_odd (s t : ℕ → ℤ) (i : ℕ) :
    vertex s t (2*i+1) = t i := by
  rw [vertex, if_neg (by omega), show (2*i+1)/2=i by omega]

/-- Signed incoming prefix imbalance. Edge 0 is the empty incoming boundary. -/
def carry (s t : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => vertex s t k - carry s t k

theorem carry_even (s t : ℕ → ℤ) (n : ℕ) :
    carry s t (2*n) = (∑ i ∈ Finset.range n, t i) - ∑ i ∈ Finset.range n, s i := by
  induction n with
  | zero => simp [carry]
  | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega]
      simp only [carry, vertex_odd, vertex_even]
      rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
      omega

def charge (P z : ℤ) : ℤ :=
  if z % P = 0 then 0 else P + z % P

theorem charge_congr (P z : ℤ) : charge P z ≡ z [ZMOD P] := by
  by_cases h : z % P = 0
  · rw [charge, if_pos h]
    simpa only [h] using Int.mod_modEq z P
  · rw [charge, if_neg h]
    exact (Int.add_modEq_left (n:=P) (a:=z % P)).trans (Int.mod_modEq z P)

theorem charge_range {P : ℤ} (hP : 0<P) (z : ℤ) :
    charge P z=0 ∨ (P≤charge P z ∧ charge P z≤2*P-1) := by
  by_cases h : z % P = 0
  · exact Or.inl (by simp [charge,h])
  · have h₁ := Int.emod_nonneg z (ne_of_gt hP)
    have h₂ := Int.emod_lt_of_pos z hP
    exact Or.inr (by rw [charge,if_neg h];omega)

/-- Explicit packet sizes on the path s0,t0,...,s(n-1),t(n-1). The
two boundary charges vanish; everything else is an ordinary edge.
Only congruence of the aggregate signed margins is needed for this step. -/
theorem residue_path (s t : ℕ → ℤ) (n : ℕ) {P : ℤ} (hP : 0<P)
    (balance : (∑ i ∈ Finset.range n, s i) ≡ (∑ i ∈ Finset.range n, t i) [ZMOD P]) :
    ∃ e : ℕ → ℤ, e 0=0 ∧ e (2*n)=0 ∧
      (∀ k, e k=0 ∨ (P≤e k ∧ e k≤2*P-1)) ∧
      (∀ k, P ∣ vertex s t k - (e k+e (k+1))) := by
  refine ⟨fun k => charge P (carry s t k), ?_, ?_, ?_, ?_⟩
  · simp [carry,charge]
  · have hz : carry s t (2*n) ≡ 0 [ZMOD P] := by
      rw [carry_even]
      simpa only [sub_self] using
        (Int.ModEq.refl (n:=P) (∑ i ∈ Finset.range n, t i)).sub balance
    have hr : carry s t (2*n) % P = 0 := by
      simpa only [Int.zero_emod] using hz.eq
    simp [charge, hr]
  · exact fun k => charge_range hP (carry s t k)
  · intro k
    apply Int.modEq_iff_dvd.mp
    exact ((charge_congr P _).add (charge_congr P _)).trans (by
      rw [carry, show carry s t k + (vertex s t k - carry s t k) = vertex s t k by omega])

/-- The crude degree-two bound guarantees nonnegativity. A leaf and either
endpoint of the path only uses one charge, so callers can also use a
sharper degree bound there. -/
theorem residue_nonnegative {P x u v : ℤ} (hP : 0<P)
    (hu : u=0 ∨ (P≤u ∧ u≤2*P-1))
    (hv : v=0 ∨ (P≤v ∧ v≤2*P-1))
    (hx : 2*(2*P-1)≤x) : 0≤x-(u+v) := by
  rcases hu with hu|⟨_,hu⟩ <;> rcases hv with hv|⟨_,hv⟩ <;> omega

#print axioms carry_even
#print axioms residue_path
#print axioms residue_nonnegative
end RectangularH3.EarlyResidue47
