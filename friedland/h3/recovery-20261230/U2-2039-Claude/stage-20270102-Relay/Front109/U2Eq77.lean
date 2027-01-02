import U2Send77
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {m d r : ℕ}

/-- The projection onto a quotient by B is taken in the ambient
    second-factor space of one group. -/
def rankAt (B U : Submodule ℂ Y) := finrank ℂ ↥(U.map B.mkQ)

theorem rank_formula (B U : Submodule ℂ Y) :
    rankAt B U + finrank ℂ ↥(U ⊓ B) = finrank ℂ ↥U := by
  unfold rankAt
  have h := RectangularH3.DuetU2.finrank_map_mkQ_add B U
  have t := U.finrank_sup_add_finrank_inf_eq B
  omega

/-- W0 = D₀ W, Ws = D★ W and E = D★ W'. A and B are the two
    prescribed intersections inside the physical group. -/
theorem eq77 (W W0 Ws E : Submodule ℂ X) (A B : Submodule ℂ Y)
    (dw : finrank ℂ ↥W=d) (dz : finrank ℂ ↥W0=d) (ds : finrank ℂ ↥Ws=d)
    (de : finrank ℂ ↥E+r=d) (sub : E≤Ws)
    (we : Disjoint W E) (ze : Disjoint W0 E)
    (ab : Disjoint A B) (ad : finrank ℂ ↥A=d)
    (room : finrank ℂ ↥E≤finrank ℂ ↥B)
    (size : finrank ℂ X=finrank ℂ Y) :
    ∃ Ψ : X ≃ₗ[ℂ] Y, W.map Ψ.toLinearMap=A ∧
      E.map Ψ.toLinearMap≤B ∧
      Ws.map Ψ.toLinearMap ⊓ B=E.map Ψ.toLinearMap ∧
      rankAt B (W0.map Ψ.toLinearMap)=d ∧ rankAt B (Ws.map Ψ.toLinearMap)=r := by
  let R : Fin 3 → Submodule ℂ X := ![W,W0,Ws]
  have cap : d+finrank ℂ ↥B≤finrank ℂ X := by
    have h := A.finrank_sup_add_finrank_inf_eq B
    rw [disjoint_iff.mp ab,finrank_bot] at h
    have := Submodule.finrank_le (A ⊔ B)
    omega
  have req (i : Fin 3) : finrank ℂ ↥(R i)+finrank ℂ ↥B≤finrank ℂ X+finrank ℂ ↥(R i ⊓ E) := by
    have eq : finrank ℂ ↥(R i)=d := by fin_cases i; exact dw;exact dz;exact ds
    omega
  obtain ⟨S,es,dim,hit⟩ := keep_all R E room req
  have ws : Disjoint W S := disjoint_iff.mpr ((hit 0).trans (disjoint_iff.mp we))
  have z : W0 ⊓ S=⊥ := (hit 1).trans (disjoint_iff.mp ze)
  have s : Ws ⊓ S=E := (hit 2).trans (inf_eq_right.mpr sub)
  obtain ⟨Ψ,f,g⟩ := send W S A B ws ab (dw.trans ad.symm) dim size
  have eq (P : Submodule ℂ X) :
      P.map Ψ.toLinearMap ⊓ B=(P ⊓ S).map Ψ.toLinearMap := by
    rw [←g,Submodule.map_inf _ Ψ.injective]
  have h : Ws.map Ψ.toLinearMap ⊓ B=E.map Ψ.toLinearMap := by rw [eq,s]
  have dm (P : Submodule ℂ X) : finrank ℂ ↥(P.map Ψ.toLinearMap)=finrank ℂ ↥P :=
    (Submodule.equivMapOfInjective Ψ.toLinearMap Ψ.injective P).finrank_eq.symm
  refine ⟨Ψ,f,(Submodule.map_mono es).trans g.le,h,?_,?_⟩
  · have hz := rank_formula B (W0.map Ψ.toLinearMap)
    rw [eq,z,Submodule.map_bot,finrank_bot,dm] at hz
    omega
  have hs := rank_formula B (Ws.map Ψ.toLinearMap)
  rw [h,dm,dm] at hs
  omega

#print axioms eq77
end
end RectangularH3.U2Jan.High77
