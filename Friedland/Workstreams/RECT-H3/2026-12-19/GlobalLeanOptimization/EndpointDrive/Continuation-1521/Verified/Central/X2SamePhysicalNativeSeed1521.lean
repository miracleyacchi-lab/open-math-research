import X2ActualReceiverSplit1521

namespace RectangularH3.X2
open LinearMap

variable {K N R F : Type*} [Field K]

theorem x2_actual_receiver_quot_read1521
    (J : (F → K) →ₗ[K] (N → K)) (P : (N → K) →ₗ[K] (R → K))
    (hJ : Function.Injective J) (hP : Function.Surjective P)
    (hK : P.ker = LinearMap.range J) :
    ∃ (S : (N → K) ≃ₗ[K] (F → K) × (R → K))
      (h : Function.Bijective (frameTop0203 S J)),
      actualNormalizedQuot0203 S J h = P := by
  obtain ⟨S,h,hS⟩ := x2_actual_receiver_split1521 J P hJ hP hK
  have h0 (y : F → K) : frameTail0203 S J y = 0 := by
    change (S (J y)).2 = 0
    rw [hS]
    have hk : J y ∈ P.ker := hK.symm ▸ (show J y ∈ LinearMap.range J from ⟨y,rfl⟩)
    exact hk
  refine ⟨S,h,?_⟩
  apply LinearMap.ext
  intro y
  change (S y).2 - frameTail0203 S J
    ((LinearEquiv.ofBijective (frameTop0203 S J) h).symm (S y).1) = P y
  rw [h0,sub_zero,hS]

#print axioms x2_actual_receiver_quot_read1521
end RectangularH3.X2


namespace RectangularH3.X2
open LinearMap

variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]

/-- Normalize the exact physical (77)/(78) receiver witness, not a new
full-rank test with unrelated coordinates. The literal original record,
both projected axes, and the three coefficient frames are unchanged. -/
theorem x2_same_physical_native_seed1521
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (g p : G)
    (P : (I₀ → K) →ₗ[K] (I → K)) (R : (J₀ → K) →ₗ[K] (J → K))
    (hY : Function.Injective (nativeYMarked0203 A g))
    (hZ : Function.Injective (nativeZUsed0203 A g p))
    (hP : Function.Surjective P) (hR : Function.Surjective R)
    (hPk : P.ker = LinearMap.range (nativeYMarked0203 A g))
    (hRk : R.ker = LinearMap.range (nativeZUsed0203 A g p))
    (hs : ∀u, Function.Injective (A.donor u).slope)
    (hb : ∀u (i : B u), (A.donor u).slope (.inl i) ≠ A.anchor u)
    (ht : ∀u (i : T u), (A.donor u).slope (.inr (.inr i)) ≠ A.anchor u) :
    ∃ (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
      (hp : NativePivotGuard0203 A g p SY SZ),
      normalizedPhysicalRow0203 A g p SY SZ hp =
        ⟨fun u => (A.donor u).project P R,A.w,A.wp,A.wc,A.anchor⟩ := by
  obtain ⟨SY,hy,hPy⟩ := x2_actual_receiver_quot_read1521 _ _ hY hP hPk
  obtain ⟨SZ,hz,hRz⟩ := x2_actual_receiver_quot_read1521 _ _ hZ hR hRk
  refine ⟨SY,SZ,⟨hy,hz,hs,hb,ht⟩,?_⟩
  unfold normalizedPhysicalRow0203
  rw [hPy,hRz]

#print axioms x2_same_physical_native_seed1521
end RectangularH3.X2
