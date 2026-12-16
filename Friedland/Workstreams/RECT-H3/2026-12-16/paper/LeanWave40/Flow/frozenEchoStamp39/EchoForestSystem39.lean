import EchoForestCriteria39
import EchoForestInverse39

/-! A single small modular inverse and its probe responses suffice.
Arbitrary individual row denominators and signs may be cleared.
No native evaluation or axiom is used in the transfer theorem. -/
namespace RectangularH3.Wide29.Forest39
noncomputable section
variable {R E K W : Type} {q p : ℕ}
    [Fintype K] [Fintype W] [DecidableEq W]
    {B : Frame R E K q} {σ : W → E × K} {r₀ : R} {c : K}

def LiftRow (v : W → ℤ) (y : W → ℂ) := ∃ m : ℂ, ∀ u, (v u : ℂ)=m*y u

omit [DecidableEq W] in
theorem LiftRow.zero {v : W → ℤ} {y x : W → ℂ} (a : LiftRow v y) (e : dot y x=0) :
    applyRow v x=0 := by
  obtain ⟨m,t⟩ := a
  calc
    applyRow v x=m*dot y x := by
      unfold applyRow dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [t,mul_assoc]
    _ = 0 := by rw [e,mul_zero]

structure Stamp [Fact p.Prime] (B : Frame R E K q) (σ : W → E × K) (r₀ : R) (c : K)
    (A : Matrix W W ℤ) (V : Matrix W W (ZMod p)) (k : W) : Prop where
  inverse : V*A.map (Int.castRingHom (ZMod p))=1
  entries : ∀ i, i≠k → ∃ y, EqRow B σ r₀ c y ∧ LiftRow (A i) y
  boundary : ∀ y, Probe B σ r₀ c y →
    ∃ v, LiftRow v y ∧ applyRow v (fun w => V w k)≠0

theorem Stamp.full [Fact p.Prime]
    {A : Matrix W W ℤ} {V : Matrix W W (ZMod p)} {k : W}
    (C : Stamp B σ r₀ c A V k) : Full B σ r₀ c := by
  intro x rows y h e u
  obtain ⟨v,hv,hz⟩ := C.boundary y h
  have all (i : W) (ne : i≠k) : applyRow (A i) x=0 := by
    obtain ⟨z,hz,t⟩ := C.entries i ne
    exact t.zero (rows z hz)
  exact congrFun (discharge C.inverse hz x all (hv.zero e)) u

#print axioms LiftRow.zero
#print axioms Stamp.full
end
end RectangularH3.Wide29.Forest39
