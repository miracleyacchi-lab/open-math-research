import CoreFanActualStack416
import CoreFanMotionRationalGuard314

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

set_option maxHeartbeats 650000 in
/-- One rational original configuration carries the entire outer plane and
every labelled inner kernel. Only the pair-test readout must be polynomial
on this arc (it is constant on the fixed-pair vertical word). -/
theorem actual_rational_shared_flag606 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ) :
    Generic (fun x₀ : σ → ℂ =>
      ∀ (x : ℂ → σ → ℂ) (p q : σ → Polynomial ℂ) (e : Polynomial ℂ)
        (Q : Fin r → Matrix (PairArm300 a b) (Fin a × Fin b) (Polynomial ℂ)),
        x 0=x₀ → e.eval 0≠0 → (∀ j, (q j).eval 0≠0) →
        (∀ t, e.eval t≠0 → ∀ j, (q j).eval t*x t j=(p j).eval t) →
        (∀ t, e.eval t≠0 → ∀ i,
          atParam (Q i) t=((extendedPair308 inc i).transpose).map (eval (x t))) →
        ∃ g : Polynomial ℂ, g.eval 0≠0 ∧ (∀ t, g.eval t≠0 → e.eval t≠0) ∧
        ∀ z : Fin a × Fin b → ℂ,
          dotProductEquiv ℂ (Fin a × Fin b) z∈(extendedContact308 inc word x₀).dualAnnihilator →
          (∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧
            ∀ t, g.eval t≠0 →
              dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
                (extendedContact308 inc word (x t)).dualAnnihilator) ∧
          ∀ i, atParam (Q i) 0 *ᵥ z=0 →
            ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧
              ∀ t, g.eval t≠0 →
                dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
                  (extendedContact308 inc word (x t)).dualAnnihilator ∧
                atParam (Q i) t *ᵥ ((atParam V t).col ())=0) := by
  classical
  obtain ⟨d,B,hFlag⟩ := fan_weighted_flag_matrix382 inc word
  let P (i : Fin r) := (extendedPair308 inc i).transpose
  obtain ⟨n,hB,hOpen⟩ := fan_global_rank_open306 B
  choose nP hP hPOpen using fun i : Fin r => fan_global_rank_open306 (B.fromRows (P i))
  obtain ⟨guard,hg,hGuard⟩ := hFlag.and (hOpen.and (generic_forall hPOpen))
  refine ⟨guard,hg,?_⟩
  intro x₀ hx x p q e Q h0 he hq hCoord hPair
  have hBase := hGuard x₀ hx
  have hA (t : ℂ) (_ : e.eval t≠0) :
      (B.map (eval (x t))).rank≤(B.map (eval (x 0))).rank := by
    rw [h0,hBase.2.1]
    exact hB _
  have hStack (i : Fin r) (t : ℂ) (_ : e.eval t≠0) :
      ((B.fromRows (P i)).map (eval (x t))).rank≤((B.fromRows (P i)).map (eval (x 0))).rank := by
    rw [h0,hBase.2.2 i]
    exact hP i _
  obtain ⟨N,nG,_,hnG,hK,hN,hOuter,hInner,_⟩ :=
    rational_stack_sections415 B P Q x p q e he hq hCoord hPair hA hStack
  obtain ⟨eG,heG,hReg⟩ := rational_guard_pullback314 guard x p q e he hq hCoord (by rwa [h0])
  let g := (e*nG)*eG
  have hgood (t : ℂ) (ht : g.eval t≠0) : e.eval t≠0 ∧ nG.eval t≠0 ∧ eG.eval t≠0 := by
    have hh : (e.eval t*nG.eval t)*eG.eval t≠0 := by simpa [g,Polynomial.eval_mul] using ht
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hh),
      right_ne_zero_of_mul (left_ne_zero_of_mul hh),right_ne_zero_of_mul hh⟩
  have hvMember (V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ)) (hV : N*V=0)
      (t : ℂ) (ht : g.eval t≠0) :
      dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
        (extendedContact308 inc word (x t)).dualAnnihilator := by
    apply ((hGuard (x t) (hReg t (hgood t ht).2.2)).1.1 _).mp
    change (atParam V t).col () ∈ ker (B.map (eval (x t))).mulVecLin
    rw [← hK t (hgood t ht).2.1]
    apply LinearMap.mem_ker.mpr
    have hZero : atParam (N*V) t=0 := by rw [hV]; ext i j; exact map_zero (Polynomial.evalRingHom t)
    rw [atParam_mul] at hZero
    funext i
    exact congrFun (congrFun hZero i) ()
  refine ⟨g,by simp [g,Polynomial.eval_mul,he,hnG,heG],fun t ht => (hgood t ht).1,?_⟩
  intro z hz
  have hz₀ : z∈ker (B.map (eval (x 0))).mulVecLin := by
    rw [h0]
    exact (hBase.1.1 z).mpr hz
  obtain ⟨V,hV,hNV⟩ := hOuter ⟨z,hz₀⟩
  refine ⟨⟨V,hV,hvMember V hNV⟩,fun i hi => ?_⟩
  have hzi : z∈ker (((B.fromRows (P i)).map (eval (x 0))).mulVecLin) := by
    apply LinearMap.mem_ker.mpr
    funext j
    rcases j with j|j
    · exact congrFun (LinearMap.mem_ker.mp hz₀) j
    · have hQ₀ := hPair 0 he i
      rw [hQ₀] at hi
      exact congrFun hi j
  obtain ⟨W,hW,hNW,hQW⟩ := hInner i z hzi
  refine ⟨W,hW,fun t ht => ⟨hvMember W hNW t ht,?_⟩⟩
  have hZero : atParam (Q i*W) t=0 := by rw [hQW]; ext i j; exact map_zero (Polynomial.evalRingHom t)
  rw [atParam_mul] at hZero
  funext j
  exact congrFun (congrFun hZero j) ()

#print axioms actual_rational_shared_flag606
end
end RectangularH3.FortyEight.SmallWide
