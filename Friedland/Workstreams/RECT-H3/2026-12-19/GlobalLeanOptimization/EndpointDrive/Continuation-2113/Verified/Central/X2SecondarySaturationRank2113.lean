import X2ActualFullFreeOrbit0134

namespace RectangularH3.X2
open RectangularH3.X1 Matrix Module

variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G → Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
variable [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
variable [Fintype I] [Fintype J]

/-- Physical (78) saturation with the whole third space over the
secondary owner's original basic labels yields the exact *absolute*
rank of that same native label matrix. -/
theorem x2_secondary_saturation_rank2113
    (A : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G) (s : Finset (B j))
    (hSat : Submodule.span K (Set.range (A.core i j)) ⊔
      s.sup (fun l => (freeThirdColumn0134 (J:=J) ((A.donor j).y (.inl l))).range) = ⊤) :
    (augmentedFreeThird0134 (A.core i j) A.freeBasicY
      (s.map ⟨Sigma.mk j,sigma_mk_injective⟩)).rank = Fintype.card I * Fintype.card J := by
  classical
  let sj : Finset (rawBasic0134 (B:=B)) := s.map ⟨Sigma.mk j,sigma_mk_injective⟩
  change (augmentedFreeThird0134 (A.core i j) A.freeBasicY sj).rank = _
  rw [Matrix.rank_eq_finrank_span_cols]
  have hr : Set.range (augmentedFreeThird0134 (A.core i j) A.freeBasicY sj).col =
      Set.range (A.core i j) ∪ Set.range (fun c : sj × J =>
        freeThirdColumn0134 (A.freeBasicY c.1) (Pi.basisFun K J c.2)) := by
    ext y
    constructor
    · rintro ⟨c,rfl⟩
      cases c with
      | inl c => exact Or.inl ⟨c,rfl⟩
      | inr c => exact Or.inr ⟨c,rfl⟩
    · rintro (⟨c,rfl⟩|⟨c,rfl⟩)
      · exact ⟨Sum.inl c,rfl⟩
      · exact ⟨Sum.inr c,rfl⟩
  rw [hr,Submodule.span_union,span_freeThird_coordinate_columns0134]
  unfold sj
  rw [Finset.sup_map]
  change finrank K ↥(Submodule.span K (Set.range (A.core i j)) ⊔
    s.sup (fun l => (freeThirdColumn0134 (J:=J) ((A.donor j).y (.inl l))).range)) = _
  rw [hSat,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_prod]

#print axioms x2_secondary_saturation_rank2113
end RectangularH3.X2
