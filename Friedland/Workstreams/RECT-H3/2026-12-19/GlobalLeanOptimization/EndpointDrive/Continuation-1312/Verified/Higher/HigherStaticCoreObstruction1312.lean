import SharedSpineActualContactSchubertCount

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module MvPolynomial

/-- The exact falsifying polynomial required by the static HIGHER route.
Under a strict budget violation it suffices to hit this single test on
a genuine raw same-support point; no dominance assertion is needed. -/
theorem higher_static_core_obstruction1312
    {K : Type} [Field K] {k E p H s b L w m j : ℕ}
    (hE : E=H+p) (hp : p=s+w) (hR : w+H=b+L) (hdepth : L=w+m+j)
    (hb : p*H < k*(m+j)*s) :
    ∃ Q : MvPolynomial (Fin k × Fin E × (Fin s ⊕ Fin b)) K, Q ≠ 0 ∧
      ∀ R : ActualNormalContactReadback K k E p s b L w,
        eval (fun t => R.frame t.1 t.2.1 t.2.2) Q = 0 := by
  have hs : H-b=m+j := by omega
  have hc : Fintype.card (Fin H) * Fintype.card (Fin p) <
      Fintype.card (Fin k) * (Fintype.card (Fin H)-Fintype.card (Fin b)) *
        Fintype.card (Fin s) := by
    simpa only [Fintype.card_fin,hs,Nat.mul_comm p H] using hb
  obtain ⟨Q,hQ,hbad⟩ := schubert_common_normal_incidence_uniform
    (K := K) (I := Fin k) (E := Fin E) (H := Fin H) (P := Fin p)
    (S := Fin s) (W := Fin w) (B := Fin b) (L := Fin L)
    (by simpa only [Fintype.card_fin] using hE) (by simpa only [Fintype.card_fin] using hp)
    (by simpa only [Fintype.card_fin] using hR) hc
  refine ⟨Q,hQ,?_⟩
  intro R
  let : AddCommGroup R.X := R.addX
  let : Module K R.X := R.modX
  let : FiniteDimensional K R.X := R.finiteX
  have hX : finrank K R.X = E := by
    rw [← Subspace.dual_finrank_eq,R.coord.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  have hp' : finrank K R.support = p := R.support_dim
  have htan' : ∀ i, finrank K (R.tangent i) = L := R.tangent_dim
  have hplane := same_support_schubert_plane_of_local_support (E := E) (p := p)
    (H := H) (L := L) (w := w) (m := m) (j := j) (s := s) R.tangent R.support hX hp'
    (by omega) htan' R.localSupport_dim (by omega) hdepth
  have hinc : ∃ G : Submodule K R.X, finrank K G = Fintype.card (Fin H) ∧
      ∀ i, Fintype.card (Fin H)-Fintype.card (Fin b) ≤ finrank K (R.tangent i ⊓ G : Submodule K R.X) := by
    refine ⟨R.support.dualCoannihilator,by simpa only [Fintype.card_fin] using hplane.1,?_⟩
    intro i
    simpa only [Fintype.card_fin,hs] using (hplane.2 i).le
  exact hbad R.X R.coord R.frame R.tangent
    (actualContactFrame_injective R (by omega))
    (by simpa only [Fintype.card_fin] using htan') R.physical hinc

#print axioms higher_static_core_obstruction1312
end RectangularH3.SharedSpine
