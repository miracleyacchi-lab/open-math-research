import Mathlib.LinearAlgebra.Quotient.Basic

namespace RectangularH3.SmallWide.Split157
open LinearMap Submodule
variable {F V E X X' J J' M Q Q' : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup E] [Module F E]
variable [AddCommGroup X] [Module F X] [AddCommGroup X'] [Module F X']
variable [AddCommGroup J] [Module F J] [AddCommGroup J'] [Module F J']
variable [AddCommGroup M] [Module F M]
variable [AddCommGroup Q] [Module F Q] [AddCommGroup Q'] [Module F Q']

/-- The complete tail coefficient block, before discarding noncore columns,
is determined by its physical kernel and earlier-tail restriction. -/
theorem nested_range (T : V →ₗ[F] E) (W : X →ₗ[F] V) (N : J →ₗ[F] X)
    (hN : N.range = (T.comp W).ker) :
    (W.comp N).range = (W.range ⊓ T.ker : Submodule F V) := by
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨⟨N j,rfl⟩,?_⟩
    have h : N j ∈ (T.comp W).ker := hN ▸ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mp h
  · rintro ⟨⟨x,rfl⟩,hx⟩
    have h : x ∈ (T.comp W).ker := hx
    rw [← hN] at h
    obtain ⟨j,rfl⟩ := h
    exact ⟨j,rfl⟩

/-- After applying the actual core middle map, replacing the entire
nested kernel frame has no effect on its physical row span. -/
theorem tail_block_range_eq
    (T : V →ₗ[F] E) (P : V →ₗ[F] M)
    (W : X →ₗ[F] V) (W' : X' →ₗ[F] V)
    (N : J →ₗ[F] X) (N' : J' →ₗ[F] X')
    (hW : W.range = W'.range)
    (hN : N.range = (T.comp W).ker)
    (hN' : N'.range = (T.comp W').ker) :
    (P.comp (W.comp N)).range = (P.comp (W'.comp N')).range := by
  rw [LinearMap.range_comp (W.comp N) P, LinearMap.range_comp (W'.comp N') P, nested_range T W N hN,
    nested_range T W' N' hN',hW]

private theorem transport_span (S : Submodule F M) (a : M →ₗ[F] Q) (b : M →ₗ[F] Q')
    (hb : Function.Surjective b) (hk : a.ker=b.ker) (ha : S.map a=⊤) : S.map b=⊤ := by
  apply top_unique
  intro v _
  obtain ⟨w,rfl⟩ := hb v
  have hw : a w ∈ S.map a := ha.symm ▸ mem_top
  obtain ⟨z,hz,he⟩ := hw
  have hz' : z-w ∈ a.ker := by rw [LinearMap.mem_ker,map_sub,he,sub_self]
  rw [hk,LinearMap.mem_ker,map_sub,sub_eq_zero] at hz'
  exact ⟨z,hz,hz'⟩

/-- Equivalent coordinate presentations of the same physical receiving
quotient have identical spanning tests. -/
theorem quotient_span_iff (S : Submodule F M) (A : M →ₗ[F] Q) (B : M →ₗ[F] Q')
    (hA : Function.Surjective A) (hB : Function.Surjective B) (h : A.ker=B.ker) :
    S.map A=⊤ ↔ S.map B=⊤ :=
  ⟨transport_span S A B hB h, transport_span S B A hA h.symm⟩

/-- Fixed ordinary/pure/completion rows are kept in S.  Changing a
complete tail basis and receiver quotient chart together is harmless. -/
theorem paired_seat_full_rank_iff
    (S : Submodule F M) (T : V →ₗ[F] E) (P : V →ₗ[F] M)
    (W : X →ₗ[F] V) (W' : X' →ₗ[F] V)
    (N : J →ₗ[F] X) (N' : J' →ₗ[F] X')
    (hW : W.range = W'.range)
    (hN : N.range = (T.comp W).ker)
    (hN' : N'.range = (T.comp W').ker)
    (A : M →ₗ[F] Q) (B : M →ₗ[F] Q')
    (hA : Function.Surjective A) (hB : Function.Surjective B) (h : A.ker=B.ker) :
    (S ⊔ (P.comp (W.comp N)).range : Submodule F M).map A=⊤ ↔
    (S ⊔ (P.comp (W'.comp N')).range : Submodule F M).map B=⊤ := by
  rw [tail_block_range_eq T P W W' N N' hW hN hN']
  exact quotient_span_iff _ A B hA hB h

#print axioms paired_seat_full_rank_iff
end RectangularH3.SmallWide.Split157
