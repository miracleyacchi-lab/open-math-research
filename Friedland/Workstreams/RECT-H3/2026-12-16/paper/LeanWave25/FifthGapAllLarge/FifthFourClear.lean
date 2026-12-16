import FifthFourShared
namespace RectangularH3.OneSided.Many.Fifth.Four
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def scale (lam f : DF n) : DF n := fun i => lam i*f i

structure Seal (hn : 3≤n) (s : Option (P n) → ℂ) (lam : DF n) (u : Fin 2) (f : DF n) : Prop where
  reg : Regular hn u f
  diag : Regular hn u (scale lam f)
  tests : Tests hn s u f
  dedicated : markThird (param hn (keep u)) s none f=0
  left : markFirst (param hn (keep u)) none f=0
  right : markFirst (param hn (keep u)) none (scale lam f)=0

theorem clear_one (hn : 3≤n) (s : Option (P n) → ℂ) (hs : Function.Injective s)
    (lam : DF n) (hl : Function.Injective lam) (u : Fin 2) (f : DF n)
    (h : Seal hn s lam u f) (hr : ∀ v, f (rem v)=0) : f=0 := by
  have hrw (v) : scale lam f (rem v)=0 := by rw [scale,hr,mul_zero]
  have regulars (i : Fin n) : f (recv 0 i)=0 ∧ f (recv 1 i)=0 := by
    have h0 := h.reg i
    have h1 := h.diag i
    rw [reg_eq,hr,hr,add_zero,ite_self,add_zero] at h0
    rw [reg_eq,hrw,hrw,add_zero,ite_self,add_zero] at h1
    have hneq : lam (recv 0 i) ≠ lam (recv 1 i) := by
      intro e
      have h' := hl e
      simp at h'
    exact pair_kernel hneq h0 h1
  have hcore (r : Lot 5 n) : f (.inl r)=0 := by
    rcases r with ⟨u|d,i⟩
    · fin_cases u
      · exact (regulars i).1
      · exact (regulars i).2
    · exact solve_simple hn s hs _ f h.tests d (fun v _ => hr v) i
  have hp := pair_end hn u f hcore hr h.left
  have hq := pair_end hn u (scale lam f) (fun p => by rw [scale,hcore,mul_zero]) hrw h.right
  have hneq : lam (pair 0) ≠ lam (pair 1) := by
    intro e
    have h' := hl e
    simp at h'
  have pairZero := pair_kernel hneq hp hq
  funext j
  rcases j with j|u|v|e
  · exact hcore j
  · fin_cases u
    · exact pairZero.1
    · exact pairZero.2
  · exact hr v
  · exact Fin.elim0 e

theorem clear_pair (hn : 3≤n) (s : Option (P n) → ℂ) (hs : Function.Injective s)
    (lam : DF n) (hl : Function.Injective lam) (x y : DF n)
    (hx : Seal hn s lam 0 x) (hy : Seal hn s lam 1 y)
    (h0 : markFirst (param hn 2) none (x+y)=0)
    (h1 : markSecond (param hn 2) lam none (x+y)=0) : x=0 ∧ y=0 := by
  have hx0 := solve_dedicated hn s hs 0 x hx.tests hx.dedicated
  have hy1 := solve_dedicated hn s hs 1 y hy.tests hy.dedicated
  have hxz := solve_z hn s hs 0 x hx.tests
  have hyz := solve_z hn s hs 1 y hy.tests
  have hval := shared_cross hn x y hx.reg hy.reg (fun i => by rw [hxz,hyz,add_zero]) h0 hx0 hy1
  have hw : markFirst (param hn 2) none (scale lam x+scale lam y)=0 := by
    rw [weighted] at h1
    simpa [scale,Pi.add_def,mul_add] using h1
  have hwt := shared_cross hn (scale lam x) (scale lam y) hx.diag hy.diag
    (fun i => by simp [scale,hxz,hyz]) hw
    (by simp [scale,hx0]) (by simp [scale,hy1])
  have hneq : lam (rem 1) ≠ lam (rem 0) := by
    intro e
    have h' := hl e
    simp at h'
  have hsum : x (rem 1)+ -y (rem 0)=0 := hval
  have hdiag : lam (rem 1)*x (rem 1)+lam (rem 0)* -y (rem 0)=0 := by
    rw [mul_neg]
    exact hwt
  obtain ⟨hx1,hy0⟩ := pair_kernel hneq hsum hdiag
  rw [neg_eq_zero] at hy0
  constructor
  · apply clear_one hn s hs lam hl 0 x hx
    intro u;fin_cases u <;> assumption
  · apply clear_one hn s hs lam hl 1 y hy
    intro u;fin_cases u <;> assumption

#print axioms clear_pair
end
end RectangularH3.OneSided.Many.Fifth.Four
