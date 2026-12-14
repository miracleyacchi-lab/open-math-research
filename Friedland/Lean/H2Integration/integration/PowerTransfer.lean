import PoleBridge
import SpectralLine

/-! The rank of the full three-term map suffices. The interpolation
data need not realize the given shift itself. Preserving one nonzero
minor permits moving the shift onto the open spectral chart. -/
namespace ResearchVerification.Friedland.RectH2.TriangularRightChart
open Matrix WeightedMoments Spectral MvPolynomial
noncomputable section
set_option maxHeartbeats 4000000
variable {A G B L : Type} [Fintype B] [Fintype L] [Fintype A] [Fintype G]
    [DecidableEq B] [DecidableEq L] [DecidableEq G]

omit [DecidableEq L] [DecidableEq G] in
theorem perturb_shift (M : Fin 3 → G → A → ℂ) (H : Matrix B B ℂ)
    (E : Matrix B L ℂ) (t : ℕ) :
    ∃ K : Matrix B B ℂ, Good K ∧ (powerSum M H E t).rank ≤ (powerSum M K E t).rank := by
  obtain ⟨a,ha,hn⟩ := spectral_seed B
  let D := diagonal a
  let f : ℂ →+* MvPolynomial Unit ℂ := C
  let U : Matrix B B (MvPolynomial Unit ℂ) :=
    fun i j => f (D i j) + X () * f ((H-D) i j)
  let line := fun z : ℂ => D + z • (H-D)
  let V : Matrix (G × B) (A × L) (MvPolynomial Unit ℂ) := fun q p =>
    ∑ i : Fin 3, f (M i q.1 p.1) * ((U ^ (![0,1,t+2] i) * E.map f) q.2 p.2)
  have he (z : ℂ) : V.map (eval (fun _ => z)) = powerSum M (line z) E t := by
    let g := eval (fun _ : Unit => z)
    have hU : U.map g = line z := by
      ext i j
      rw [Matrix.map_apply]
      simp [g,U,line,f,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have hE : (E.map f).map g = E := by ext i j;simp [f,g]
    have hn' (n : ℕ) : (U^n * E.map f).map g = (line z)^n*E := by
      rw [Matrix.map_mul,Matrix.map_pow,hU,hE]
    ext q p
    change g (∑ i : Fin 3, f (M i q.1 p.1) * ((U ^ (![0,1,t+2] i) * E.map f) q.2 p.2)) = _
    rw [map_sum]
    unfold powerSum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,show g (f (M i q.1 p.1)) = M i q.1 p.1 by simp [g,f]]
    exact congrArg (M i q.1 p.1 * ·) (congrFun (congrFun (hn' (![0,1,t+2] i)) q.2) p.2)
  obtain ⟨P,hp,hr⟩ := GenericRankOpen.rank_bound_polynomial V (fun _ => 1)
  obtain ⟨z,hz,hg⟩ := good_on_line a ha hn H P hp
  refine ⟨line z,hg,?_⟩
  have h := hr (fun _ => z) hz
  rw [he 1,he z,show line 1=H by simp [line]] at h
  exact h
#print axioms perturb_shift

theorem actual_for_any_shift (M : Fin 3 → G → A → ℂ) (H : Matrix B B ℂ)
    (E : Matrix B L ℂ) (t : ℕ) (lam : Fin 3 → ℂ) (hl : Function.Injective lam)
    (hl0 : ∀ i,lam i≠0) (z0 : ℂ) (hz0 : z0≠0) (hz : ∀ i,z0≠lam i) :
    ∃ (beta : B → L → ℂ) (x : B → Fin 4 → ℂ) (z : L → ℂ)
      (V : Matrix (Nodes B L) (Nodes B L) ℂ),
        Function.Injective (nodes x z) ∧ (∀ n,nodes x z n≠0) ∧
        (∀ n i,nodes x z n≠lam i) ∧ V*chart x z beta=1 ∧
        (powerSum M H E t).rank ≤
          (Matrix.of (fun (q : G × B) (p : A × L) =>
            ∑ i : Fin 3,M i q.1 p.1*
              (projection lengths 0 V*
                diagonal (fun n : Nodes B L => (nodes x z n-lam i)⁻¹)*
                columns lengths 0 (nodes x z) (weights beta))
                ⟨.inr p.2,0⟩ ⟨.inl q.2,(0 : Fin 1)⟩) :
            Matrix (G × B) (A × L) ℂ).rank := by
  obtain ⟨K,⟨S,T,η,hs,hi,hn⟩,hr⟩ := perturb_shift M H E t
  obtain ⟨β,x,z,V,hx,h0,hp,hV,hr'⟩ := actual_of_shift M K S T E η hs hi hn t lam hl hl0 z0 hz0 hz
  exact ⟨β,x,z,V,hx,h0,hp,hV,hr.trans hr'⟩
#print axioms actual_for_any_shift
end
end ResearchVerification.Friedland.RectH2.TriangularRightChart
