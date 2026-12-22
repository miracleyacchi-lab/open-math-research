import X2SameYOwnerIntersection0245

namespace RectangularH3.X2

variable {k E H : Type*} [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup H] [Module k H]

/-- With the cotype dimension identity, no enlargement is needed:
the exact two-owner frame from the local H0 witness is already a
full-span pair in the original physical ambient space. -/
theorem same_owner_cotype_top_of_exact_dim1444 [FiniteDimensional k H]
    (U P : Submodule k H) (J : E →ₗ[k] H)
    (hJ : Function.Injective J) (hU : LinearMap.range J = U)
    (W : Submodule k E) (hW : (P.mkQ.comp J).ker = W)
    (hdim : Module.finrank k H + Module.finrank k W =
      Module.finrank k U + Module.finrank k P) : U ⊔ P = ⊤ := by
  have hI : U ⊓ P = W.map J := by
    ext z
    constructor
    · intro hz
      have hu := hz.1
      rw [← hU] at hu
      obtain ⟨x,rfl⟩ := hu
      have hx : x ∈ (P.mkQ.comp J).ker := (Submodule.Quotient.mk_eq_zero P).mpr hz.2
      exact ⟨x,hW ▸ hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have hk : x ∈ (P.mkQ.comp J).ker := hW.symm ▸ hx
      exact ⟨hU ▸ (show J x ∈ LinearMap.range J from ⟨x,rfl⟩),
        (Submodule.Quotient.mk_eq_zero P).mp hk⟩
  have hSpan : Module.finrank k (W.map J) = Module.finrank k W := by
    have he : LinearMap.range (J.comp W.subtype) = W.map J := by
      rw [LinearMap.range_comp,Submodule.range_subtype]
    have hi : Function.Injective (J.comp W.subtype) := by
      intro x y h
      exact Subtype.ext (hJ h)
    rw [← he,LinearMap.finrank_range_of_inj hi]
  have hr := Submodule.finrank_sup_add_finrank_inf_eq U P
  rw [hI,hSpan] at hr
  exact Submodule.eq_top_of_finrank_eq (by omega)

#print axioms same_owner_cotype_top_of_exact_dim1444
end RectangularH3.X2
