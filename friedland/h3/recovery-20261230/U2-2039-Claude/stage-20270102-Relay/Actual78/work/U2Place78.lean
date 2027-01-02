import U2Sum78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {m d r : ℕ}

theorem place78 (W W0 Ws E J : Submodule ℂ X) (U V H : Submodule ℂ Y)
    (dw : finrank ℂ ↥W=d) (dz : finrank ℂ ↥W0=d) (ds : finrank ℂ ↥Ws=d)
    (de : finrank ℂ ↥E+r=d) (sub : E≤Ws)
    (we : Disjoint W E) (zj : Disjoint W0 J) (ej:E≤J) (js:J≤Ws)
    (space: d+finrank ℂ ↥J+finrank ℂ ↥(U ⊓ H)≤finrank ℂ X+finrank ℂ ↥E)
    (ab : Disjoint (U ⊓ V) (U ⊓ H)) (ad : finrank ℂ ↥(U ⊓ V)=d)
    (room : finrank ℂ ↥E≤finrank ℂ ↥(U ⊓ H))
    (size : finrank ℂ X=finrank ℂ ↥U) :
    ∃ φ, Sends W W0 Ws E U V H d r φ ∧
      d+finrank ℂ ↥J≤rankAt H ((W0 ⊔ Ws).map φ)+finrank ℂ ↥E := by
  let A := V.comap U.subtype
  let B := H.comap U.subtype
  have dis : Disjoint A B := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    exact Subtype.ext (Submodule.disjoint_def.mp ab x.val ⟨x.property,hx⟩ ⟨x.property,hy⟩)
  obtain ⟨Ψ,w,e,s,z,t,y⟩ := eq78 W W0 Ws E J A B dw dz ds de sub we zj ej js
    (by unfold B;rw [restricted];exact space) dis
    ((restricted U V).trans ad) (room.trans (restricted U H).ge) size
  let φ := U.subtype.comp Ψ.toLinearMap
  have mp (P : Submodule ℂ X) : P.map φ=(P.map Ψ.toLinearMap).map U.subtype :=
    by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨Ψ y,⟨y,hy,rfl⟩,rfl⟩
      rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,rfl⟩
  refine ⟨φ,⟨U.injective_subtype.comp Ψ.injective,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold φ
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr Ψ.surjective,Submodule.map_top,Submodule.range_subtype]
  · rw [mp,w]
    exact map_comap_subtype _ _
  · rw [mp,←map_comap_subtype]
    exact Submodule.map_mono e
  · rw [mp,mp,←s]
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,h⟩
      exact ⟨y,⟨hy,h⟩,rfl⟩
    rintro ⟨y,⟨hy,h⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,h⟩
  · rw [mp,same_rank];exact z
  · rw [mp,same_rank];exact t
  rw [mp,same_rank];exact y

#print axioms place78
end
end RectangularH3.U2Jan.High77
