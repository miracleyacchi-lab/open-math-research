import U2Physical78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 38000
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] {m d r : ℕ}

/-- Include the sum with a prescribed part J of the starred space in
the family of subspaces whose intersections must not grow. -/
theorem eq78 (W W0 Ws E J : Submodule ℂ X) (A B : Submodule ℂ Y)
    (dw : finrank ℂ ↥W=d) (dz : finrank ℂ ↥W0=d) (ds : finrank ℂ ↥Ws=d)
    (de : finrank ℂ ↥E+r=d) (sub : E≤Ws)
    (we : Disjoint W E) (zj : Disjoint W0 J) (ej:E≤J) (js:J≤Ws)
    (space: d+finrank ℂ ↥J+finrank ℂ ↥B≤finrank ℂ X+finrank ℂ ↥E)
    (ab : Disjoint A B) (ad : finrank ℂ ↥A=d)
    (room : finrank ℂ ↥E≤finrank ℂ ↥B)
    (size : finrank ℂ X=finrank ℂ Y) :
    ∃ Ψ : X ≃ₗ[ℂ] Y, W.map Ψ.toLinearMap=A ∧
      E.map Ψ.toLinearMap≤B ∧
      Ws.map Ψ.toLinearMap ⊓ B=E.map Ψ.toLinearMap ∧
      rankAt B (W0.map Ψ.toLinearMap)=d ∧ rankAt B (Ws.map Ψ.toLinearMap)=r ∧
      d+finrank ℂ ↥J ≤ rankAt B ((W0 ⊔ Ws).map Ψ.toLinearMap)+finrank ℂ ↥E := by
  let L:=W0 ⊔ J
  have dl:finrank ℂ ↥L=d+finrank ℂ ↥J := by
    have l:=W0.finrank_sup_add_finrank_inf_eq J
    rw [disjoint_iff.mp zj,finrank_bot] at l
    unfold L;omega
  have eL:E≤L := ej.trans le_sup_right
  have ze:=zj.mono_right ej
  let R : Fin 4 → Submodule ℂ X := ![W,W0,Ws,L]
  have cap : d+finrank ℂ ↥B≤finrank ℂ X := by
    have h := A.finrank_sup_add_finrank_inf_eq B
    rw [disjoint_iff.mp ab,finrank_bot] at h
    have := Submodule.finrank_le (A ⊔ B)
    omega
  have req (i : Fin 4) : finrank ℂ ↥(R i)+finrank ℂ ↥B≤finrank ℂ X+finrank ℂ ↥(R i ⊓ E) := by
    fin_cases i
    · change finrank ℂ ↥W+_≤_; omega
    · change finrank ℂ ↥W0+_≤_; omega
    · change finrank ℂ ↥Ws+_≤_; omega
    change finrank ℂ ↥L+_≤finrank ℂ X+finrank ℂ ↥(L ⊓ E)
    rw [inf_eq_right.mpr eL,dl]
    exact space
  obtain ⟨S,es,dim,hit⟩ := keep_all R E room req
  have ws : Disjoint W S := disjoint_iff.mpr ((hit 0).trans (disjoint_iff.mp we))
  have z : W0 ⊓ S=⊥ := (hit 1).trans (disjoint_iff.mp ze)
  have li : L ⊓ S=E := (hit 3).trans (inf_eq_right.mpr eL)
  have s : Ws ⊓ S=E := (hit 2).trans (inf_eq_right.mpr sub)
  obtain ⟨Ψ,f,g⟩ := send W S A B ws ab (dw.trans ad.symm) dim size
  have eq (P : Submodule ℂ X) :
      P.map Ψ.toLinearMap ⊓ B=(P ⊓ S).map Ψ.toLinearMap := by
    rw [←g,Submodule.map_inf _ Ψ.injective]
  have h : Ws.map Ψ.toLinearMap ⊓ B=E.map Ψ.toLinearMap := by rw [eq,s]
  have dm (P : Submodule ℂ X) : finrank ℂ ↥(P.map Ψ.toLinearMap)=finrank ℂ ↥P :=
    (Submodule.equivMapOfInjective Ψ.toLinearMap Ψ.injective P).finrank_eq.symm
  refine ⟨Ψ,f,(Submodule.map_mono es).trans g.le,h,?_,?_,?_⟩
  · have hz := rank_formula B (W0.map Ψ.toLinearMap)
    rw [eq,z,Submodule.map_bot,finrank_bot,dm] at hz
    omega
  · have hs := rank_formula B (Ws.map Ψ.toLinearMap)
    rw [h,dm,dm] at hs
    omega
  have t:=rank_formula B (L.map Ψ.toLinearMap)
  rw [eq,li,dm,dm,dl] at t
  rw [←t]
  exact Nat.add_le_add (Submodule.finrank_mono (Submodule.map_mono
    (Submodule.map_mono (show L≤W0 ⊔ Ws from sup_le_sup le_rfl js)))) le_rfl

#print axioms eq78
end
end RectangularH3.U2Jan.High77
