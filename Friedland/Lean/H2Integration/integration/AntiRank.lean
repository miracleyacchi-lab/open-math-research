import AntiSpecialize
namespace ResearchVerification.Friedland.RectH2.Chain
open FourierMatching Matrix Module LinearMap
noncomputable section
set_option maxHeartbeats 2000000

/-- §4 in the two unbalanced cases. In HIGH take x=2h+e, k=y, n=z.
In LOW take the short-path count on the right to be 2h+e and set
k=z, n=y, w=x after swapping the indices. The parameters are common
to both choices of orientation and every length t≥3.
The rank here is that of the secondary anti-diagonal map. -/
theorem both_orientations (h k n w e : ℕ) (he : e≤1) (hk : 0<k) (hw : 0<w)
    (hk' : 11*k < 3*(2*h+e)) (hn' : 11*w < 3*n) :
    let N := n-2*w
    let f := h-k
    ∃ (p : Params n N f ((h-1)+1)) (E : BasisMap f k ((h-1)+1))
      (M : Matrix (Fin (2*w)) (Fin n) ℂ) (D : Matrix (Fin (e*w)) (Fin n) ℂ),
      Function.Injective p.l ∧ p.U.rank=N ∧ M.rank=2*w ∧
      ker M.mulVecLin=range p.U.mulVecLin ∧ (∀ z, leading p *ᵥ E z=z.1) ∧
      ∀ (low : Bool) (t : ℕ), 3≤t → ∀ bad : Set ℂ, bad.Finite →
        ∃ ε : ℂ, ε≠0 ∧ ε∉bad ∧
          finrank ℂ (range (arrayMap low t p E M D ε)) =
            min ((h+k)*n) (h*n+2*h*w+e*w) := by
  obtain ⟨p,M,D,hi,hu,hm,hkM,_,⟨E,heq⟩,hall⟩ :=
    specialize_template h k n w e he hk hw hk' hn'
  refine ⟨p,E,M,D,hi,hu,hm,hkM,heq,?_⟩
  intro low t _ bad hb
  obtain ⟨ε,hε,hbad,hr⟩ := hall (bottom p E) (variation low t p E M D) 0 bad hb
  refine ⟨ε,hε,hbad,?_⟩
  rw [array_rank]
  rw [smul_zero,add_zero] at hr
  rw [hr]
  congr 2
  ring

/-- Rank transfer for the actual first variation. The rank lower bound
only uses the displayed factorization through the projected derivative. -/
theorem projected_transfer {V W Z I J : Type}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup I] [Module ℂ I] [FiniteDimensional ℂ I]
    [AddCommGroup J] [Module ℂ J] [FiniteDimensional ℂ J]
    (A B : V →ₗ[ℂ] W) (P : W →ₗ[ℂ] Z) (hP : P.comp A=0)
    (R : I →ₗ[ℂ] J) (u : I →ₗ[ℂ] ker A) (v : Z →ₗ[ℂ] J)
    (hR : R=v.comp (((P.comp B).comp (ker A).subtype).comp u))
    (hr : finrank ℂ (range R)=min (finrank ℂ (ker A)) (finrank ℂ W-finrank ℂ (range A)))
    (bad : Set ℂ) (hb : bad.Finite) :
    ∃ θ : ℂ, θ≠0 ∧ θ∉bad ∧ finrank ℂ (range (A+θ • B)) =
        min (finrank ℂ V) (finrank ℂ W) := by
  obtain ⟨θ,hθ,ha,h⟩ := projected_rank A B P hP bad hb
  let U := (P.comp B).comp (ker A).subtype
  have hu : finrank ℂ (range R) ≤ finrank ℂ (range U) := by
    rw [hR,range_comp]
    refine le_trans (Submodule.finrank_map_le _ _) (Submodule.finrank_mono ?_)
    rintro _ ⟨x,rfl⟩
    exact ⟨u x,rfl⟩
  have hdim := finrank_range_add_finrank_ker A
  have hv := finrank_range_add_finrank_ker (A+θ • B)
  have hw := Submodule.finrank_le (range (A+θ • B))
  have hu' : finrank ℂ (range R) ≤ finrank ℂ (range ((P.comp B).comp (ker A).subtype)) := hu
  refine ⟨θ,hθ,ha,?_⟩
  omega
#print axioms both_orientations
#print axioms projected_transfer
end
end ResearchVerification.Friedland.RectH2.Chain
