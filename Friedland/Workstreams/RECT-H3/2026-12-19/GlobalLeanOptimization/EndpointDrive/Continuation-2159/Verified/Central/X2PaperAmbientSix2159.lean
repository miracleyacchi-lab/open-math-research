import X2CotypeActualAmbientRead2033

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule

variable {K G : Type*} [Field K] {b : ℕ} {m : G→ℕ}

/-- Enter the six actual k=2 active/adjacent physical planes into
one ambient symbolic point. The given planes are unchanged,
including i.Out=g.Next. Unused owners have literal coordinate fillers
of their actual dimensions, not an assumed extension of the witness. -/
theorem x2_paper_ambient_six2159 (e : Fin 6 ↪ G)
    (U : Fin 6→Submodule K (Fin b→K)) (hU : ∀u,finrank K (U u)=m (e u))
    (hm : ∀u,m u≤b) :
    ∃ x : CotypeCoord1352 G b m→K,
      ∀ u,((cotypeOwnerRaw1352 (e u)).map (eval x)).mulVecLin.range=U u := by
  classical
  let W (g : G) := Submodule.span K
    (Set.range (fun l : Fin (m g) => Pi.basisFun K (Fin b) (Fin.castLE (hm g) l)))
  have hW (g : G) : finrank K (W g)=m g := by
    have hv : LinearIndependent K
      (fun l : Fin (m g)=> Pi.basisFun K (Fin b) (Fin.castLE (hm g) l)) :=
      (Pi.basisFun K (Fin b)).linearIndependent.comp _ (Fin.castLE_injective (hm g))
    change finrank K (Submodule.span K (Set.range
      (fun l : Fin (m g)=>Pi.basisFun K (Fin b) (Fin.castLE (hm g) l))))=m g
    rw [finrank_span_eq_card hv,Fintype.card_fin]
  let T (g : G) := if h : g∈Set.range e then U h.choose else W g
  have hT (g : G) : finrank K (T g)=m g := by
    change finrank K ((if h : g∈Set.range e then U h.choose else W g) : Submodule K (Fin b→K))=m g
    by_cases h : g∈Set.range e
    · rw [dif_pos h,hU,h.choose_spec]
    · rw [dif_neg h]
      exact hW g
  obtain ⟨x,hx⟩ := x2_cotype_actual_ambient_read2033 T hT
  refine ⟨x,fun u=>?_⟩
  let h : e u∈Set.range e := ⟨u,rfl⟩
  rw [hx]
  change (if h : e u∈Set.range e then U h.choose else W (e u))=U u
  rw [dif_pos h,e.injective h.choose_spec]

#print axioms x2_paper_ambient_six2159
end RectangularH3.X2
