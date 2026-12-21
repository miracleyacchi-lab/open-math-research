import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

namespace RectangularH3.D8Representative

/-- The intersection loss used for the eight disjoint pools.
The submodules all live in one coefficient space; `U` is the common
shared-arm space (or the cumulative intersection inside it). -/
theorem choose_one_per_pool_of_finrank_le2018
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m n : ℕ} (fallback : Fin m)
    (U : Submodule K V) (hd : Module.finrank K U ≤ n)
    (W : Fin n → Fin m → Submodule K V)
    (hpool : ∀ (i : Fin n) (x : V), x ∈ U → (∀ j, x ∈ W i j) → x = 0) :
    ∃ pick : Fin n → Fin m,
      ∀ x, x ∈ U → (∀ i, x ∈ W i (pick i)) → x = 0 := by
  induction n generalizing U with
  | zero =>
    have hu : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨fun _ => fallback, fun x hx _ => by simpa only [hu, Submodule.mem_bot] using hx⟩
  | succ n ih =>
    by_cases hu : U = ⊥
    · exact ⟨fun _ => fallback, fun x hx _ => by simpa only [hu, Submodule.mem_bot] using hx⟩
    have hw : ∃ x : V, x ∈ U ∧ x ≠ 0 := by
      by_contra! h
      apply hu
      exact le_antisymm (fun x hx => by simpa only [Submodule.mem_bot] using h x hx) bot_le
    obtain ⟨x, hx, hn⟩ := hw
    have hj : ∃ j, x ∉ W 0 j := by
      by_contra! hj
      exact hn (hpool 0 x hx hj)
    obtain ⟨j, hj⟩ := hj
    let U' := U ⊓ W 0 j
    have hlt : U' < U := by
      apply lt_of_le_of_ne inf_le_left
      intro he
      have hh : x ∈ U ⊓ W 0 j := by rwa [he]
      exact hj hh.2
    have hd' : Module.finrank K U' ≤ n := by
      have h := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    obtain ⟨p, hp⟩ := ih U' hd' (fun i => W i.succ)
      (fun i y hy h => hpool i.succ y hy.1 h)
    refine ⟨Fin.cases j p, ?_⟩
    intro y hy h
    exact hp y ⟨hy, h 0⟩ (fun i => h i.succ)

#print axioms choose_one_per_pool_of_finrank_le2018

end RectangularH3.D8Representative
