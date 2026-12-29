import Cell710
namespace RectangularH3.PaperPencil
open Matrix Module LinearMap Submodule MvPolynomial RectangularH3.SharedSpine
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
variable {a b r:ℕ} {O:Type}
variable (u:PaperRawPairVars1716 a b r O→ℂ) (F:PaperRawFVars1716 a b r→ℂ)

def pair711 (i j : Fin r) : Submodule ℂ (Fin r→ℂ) :=
  span ℂ (Set.range (Sum.elim (fun _:Fin 1=>cell710 u F j i) (fun _:Fin 1=>cell710 u F i j)))

def singleton711 (j : Fin r) : Fin 1↪Fin r := ⟨fun _=>j,fun x y _=>Subsingleton.elim x y⟩

theorem rank711 (i:Fin r) (s:Fin 1↪Fin r) :
    ((high_mixed_cell_probe2227 (Sum.elim (fun j:Fin 1=>(s j,i)) (fun j:Fin 1=>(i,s j)))).map
        (eval (Sum.elim u F))).rank=finrank ℂ (pair711 u F i (s 0)) := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  let z:=Sum.elim (fun j:Fin 1=>(s j,i)) (fun j:Fin 1=>(i,s j))
  rw [high_mixed_cell_read2227 z u F]
  unfold pair711
  apply congrArg (fun z : (Fin 1⊕Fin 1)→Fin r→ℂ => finrank ℂ (span ℂ (Set.range z)))
  funext j
  rcases j with t|t
  · rw [Subsingleton.elim t (0:Fin 1)];rfl
  · rw [Subsingleton.elim t (0:Fin 1)];rfl

theorem nonzero711 (i j:Fin r) (nz:cell710 u F i j≠0) : 1≤finrank ℂ (pair711 u F i j) := by
  by_contra! h
  have v : cell710 u F i j ∈ pair711 u F i j := subset_span ⟨.inr 0,rfl⟩
  rw [Submodule.finrank_eq_zero.mp (show finrank ℂ (pair711 u F i j)=0 by omega)] at v
  exact nz v

theorem nontrivial711 {i:Fin r} (pos:0<finrank ℂ (total710 u F i)) :
    ∃k j,cell710 u F k j≠0:=by
  by_contra! fail
  have z:total710 u F i=⊥:=by
    apply eq_bot_iff.mpr
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact fail _ _
    apply span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact fail _ _
  exact pos.ne' (Submodule.finrank_eq_zero.mpr z)

theorem smaller711 (kerF:((paperRawKernelPoly1716 a b r O).map (eval u))*ᵥF=0)
    (i:Fin r) (pos:0<finrank ℂ (total710 u F i)) :
    ∃ j, j≠i ∧ finrank ℂ (pair711 u F i j)<finrank ℂ (total710 u F i) := by
  classical
  by_contra! no
  have vanish : total710 u F i=⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v=0
    funext j
    let K:=ker (LinearMap.proj j : (Fin r→ℂ) →ₗ[ℂ] ℂ)
    by_cases h:j=i
    · have sub:total710 u F i≤K:=by
        apply sup_le
        · apply span_le.mpr
          rintro _ ⟨t,rfl⟩
          subst j
          exact (kill710 u F kerF i t).2
        apply span_le.mpr
        rintro _ ⟨t,rfl⟩
        subst j
        exact (kill710 u F kerF i t).1
      exact sub hv
    have less:pair711 u F i j≤total710 u F i:=by
      apply span_le.mpr
      rintro _ ⟨t,rfl⟩
      rcases t with t|t
      · exact (le_sup_left : span ℂ (Set.range (fun j=>cell710 u F j i)) ≤ total710 u F i) (subset_span ⟨j,rfl⟩)
      exact (le_sup_right : span ℂ (Set.range (cell710 u F i)) ≤ total710 u F i) (subset_span ⟨j,rfl⟩)
    have eq:=Submodule.eq_of_le_of_finrank_le less (no j h)
    have killed:pair711 u F i j≤K:=by
      apply span_le.mpr
      rintro _ ⟨t,rfl⟩
      rcases t with t|t
      · exact (kill710 u F kerF j i).1
      · exact (kill710 u F kerF j i).2
    rw [←eq] at hv
    exact killed hv
  exact pos.ne' (Submodule.finrank_eq_zero.mpr vanish)
#print axioms smaller711
end
end RectangularH3.PaperPencil
