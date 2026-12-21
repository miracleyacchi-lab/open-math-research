import X2ActualNormalizedReceiver0203
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fin.Embedding

namespace RectangularH3.X2

variable {K G I₀ J₀ I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]

private theorem top_of_standard_receiver0203 {N R V : Type*} [Fintype N]
    [DecidableEq N] [AddCommGroup V] [Module K V] (S : V ≃ₗ[K] (N→K) × (R→K))
    (f : N → V) (hf : ∀ l,f l=S.symm (Pi.single l 1,0)) :
    frameTop0203 S (Fintype.linearCombination K f) = LinearMap.id := by
  apply (Pi.basisFun K N).ext
  intro l
  rw [Pi.basisFun_apply]
  change (S (Fintype.linearCombination K f (Pi.single l 1))).1=Pi.single l 1
  rw [Fintype.linearCombination_apply_single,one_smul,hf,S.apply_symm_apply]

/-- This constructs one real raw simultaneous top-pivot and separation
point; it asserts no independence of the as-yet unsolved W incidences. -/
theorem native_pivot_guard_witness0203 [Infinite K] (g prev : G) (hd : g≠prev)
    (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g prev J₀ J) :
    ∃ A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC, NativePivotGuard0203 A g prev SY SZ := by
  classical
  let ι (u : G) : (Site0203 B Q T u ⊕ Unit) ↪ K :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  let y : ∀ u,Site0203 B Q T u→I₀→K := fun u l =>
    if h : u=g then SY.symm (Pi.single (h ▸ l) 1,0) else 0
  let z : ∀ u,Site0203 B Q T u→J₀→K := fun u l =>
    if h : u=g then SZ.symm (Pi.single (.inl (h ▸ l)) 1,0)
    else if h : u=prev then SZ.symm (Pi.single (.inr (h ▸ l)) 1,0) else 0
  let A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC :=
    ⟨fun u => ⟨fun l => ι u (.inl l),0,y u,z u⟩,0,0,0,fun u => ι u (.inr ())⟩
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · change Function.Bijective (frameTop0203 SY (Fintype.linearCombination K (y g)))
    rw [top_of_standard_receiver0203 SY (y g) (by intro l; simp [y])]
    exact Function.bijective_id
  · change Function.Bijective (frameTop0203 SZ (Fintype.linearCombination K (Sum.elim (z g) (z prev))))
    rw [top_of_standard_receiver0203 SZ _]
    · exact Function.bijective_id
    · intro l
      cases l with
      | inl l => simp [z]
      | inr l => simp [z,Ne.symm hd]
  · intro u l l' h
    have hh : Sum.inl l = Sum.inl l' := (ι u).injective h
    exact Sum.inl.inj hh
  · intro u l h
    have he : Sum.inl (.inl l : Site0203 B Q T u) = Sum.inr () := (ι u).injective h
    cases he
  · intro u l h
    have he : Sum.inl (.inr (.inr l) : Site0203 B Q T u) = Sum.inr () := (ι u).injective h
    cases he

#print axioms native_pivot_guard_witness0203
end RectangularH3.X2
