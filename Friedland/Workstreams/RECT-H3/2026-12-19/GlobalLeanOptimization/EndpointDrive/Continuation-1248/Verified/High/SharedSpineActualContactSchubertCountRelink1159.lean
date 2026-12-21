import SharedSpineSchubertNormalIncidenceUniformRelink1159
import SharedSpineSameSupportSchubertRelink1159

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module MvPolynomial

/-- Readback of one genuine contact configuration. The common support is
the actual P, not an arbitrary Grassmannian witness. The quotient carrier and
its coordinate isomorphism may vary with the raw contact point. -/
structure ActualNormalContactReadback (K : Type) [Field K]
    (k E p s b L w : ℕ) where
  X : Type
  [addX : AddCommGroup X]
  [modX : Module K X]
  [finiteX : FiniteDimensional K X]
  coord : Dual K X ≃ₗ[K] (Fin E → K)
  frame : Fin k → Matrix (Fin E) (Fin s ⊕ Fin b) K
  tangent : Fin k → Submodule K X
  support : Submodule K (Dual K X)
  support_dim : finrank K support = p
  tangent_dim : ∀ i, finrank K (tangent i) = L
  localSupport_dim : ∀ i, finrank K (support ⊓ (tangent i).dualAnnihilator : Submodule K (Dual K X)) = s
  physical : ∀ i, LinearMap.range (frame i).mulVecLin =
    (tangent i).dualAnnihilator.map coord.toLinearMap

/-- The true projected normal range and dimensions already guarantee that
the selected frame has independent columns. No extra pivot rank assumed. -/
theorem actualContactFrame_injective
    {K : Type} [Field K] {k E p s b L w : ℕ}
    (B : ActualNormalContactReadback K k E p s b L w)
    (hd : s+b+L=E) (i : Fin k) : Function.Injective (B.frame i).mulVec := by
  classical
  let : AddCommGroup B.X := B.addX
  let : Module K B.X := B.modX
  let : FiniteDimensional K B.X := B.finiteX
  have hX : finrank K B.X = E := by
    rw [← Subspace.dual_finrank_eq,B.coord.finrank_eq,Module.finrank_pi,Fintype.card_fin]
  have hN := Subspace.finrank_add_finrank_dualAnnihilator_eq (B.tangent i)
  rw [B.tangent_dim i,hX] at hN
  have hr : finrank K (LinearMap.range (B.frame i).mulVecLin) = s+b := by
    rw [B.physical,B.coord.finrank_map_eq]
    omega
  have hk := LinearMap.finrank_range_add_finrank_ker (B.frame i).mulVecLin
  rw [hr,Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hk
  change Function.Injective (B.frame i).mulVecLin
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

/-- The normal Schubert bound is produced from actual same-support readbacks,
as long as every nonzero polynomial can reach one such contact point on the
common raw chart. The geometric constructions establish that reachability
by a special physical Q-point and simultaneous raw pivot pullback. -/
theorem schubert_count_from_same_support_readback
    {K : Type} [Field K] {k E p H s b L w m j : ℕ}
    (hE : E=H+p) (hp : p=s+w) (hR : w+H=b+L) (hdepth : L=w+m+j)
    (reach : ∀ Q : MvPolynomial (Fin k × Fin E × (Fin s ⊕ Fin b)) K, Q ≠ 0 →
      ∃ B : ActualNormalContactReadback K k E p s b L w,
        eval (fun t => B.frame t.1 t.2.1 t.2.2) Q ≠ 0) :
    k*(m+j)*s ≤ p*H := by
  by_contra! hb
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
  obtain ⟨R,hR_Q⟩ := reach Q hQ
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
  exact hR_Q (hbad R.X R.coord R.frame R.tangent
    (actualContactFrame_injective R (by omega))
    (by simpa only [Fintype.card_fin] using htan') R.physical hinc)

#print axioms schubert_count_from_same_support_readback
end RectangularH3.SharedSpine
