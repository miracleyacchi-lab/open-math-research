import ThirdG7FinitePairedSlots2018
import ThirdG7FullResidualAppend1920

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K I SL SR P Q : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype SL] [DecidableEq SL] [Fintype SR] [DecidableEq SR]
  [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] {m l r k : ℕ}

abbrev G7ResidualCodes (J : Type*) := Unit ⊕ (Unit ⊕ (Unit ⊕ J))

def g7ResidualDomain {J : Type*} (m l r k : ℕ) : G7ResidualCodes J → ℕ
  | .inl _ => m
  | .inr (.inl _) => m+l
  | .inr (.inr (.inl _)) => m+r
  | .inr (.inr (.inr _)) => (m+l)+k

structure G7ResidualPathData (d : MvPolynomial (Fin m) K)
    (I : Type*) (n : ℕ) where
  D : MvPolynomial (Fin n) K
  G : Localization.Away d →+* Localization.Away D
  x : I → Localization.Away D
  y : I → Localization.Away D

def G7CodeResidualRead {n : ℕ} (d : MvPolynomial (Fin m) K)
    (C : G7ResidualPathData d I n) (z : Fin m → K) (hd : eval z d ≠ 0)
    (x y : I → K) : Prop :=
  ∃ (t : Fin n → K) (ht : eval t C.D ≠ 0),
    let f : Localization.Away C.D →ₐ[K] K := @g7PathEval K _ n C.D t ht
    f ∘ C.x = x ∧ f ∘ C.y = y ∧ ∀ v, f (C.G v) = g7PathEval d z hd v

set_option maxHeartbeats 25000 in
/-- All four residual branches are a fixed finite family on the original
stacked physical charts. The paired case consumes both its finite right
pivot choice and all off-pivot slots after the left append. Zero and
one-sided branches introduce exactly zero or the live complement slots.
No actual factor is included in the chart code. -/
theorem g7_four_residual_extensions2018
    (d : MvPolynomial (Fin m) K)
    (A : Matrix SL I (Localization.Away d)) (cL : SL ↪ I)
    (B : Matrix SR I (Localization.Away d)) (cR : SR ↪ I)
    (hAL : IsUnit (A.submatrix id cL).det) (hBR : IsUnit (B.submatrix id cR).det)
    (eL : {i // i ∉ Set.range cL} ≃ Fin l) (eR : {i // i ∉ Set.range cR} ≃ Fin r)
    (eP : ∀ j : {i // i ∉ Set.range cR},
      {t : {i // i ∉ Set.range cR} // t ≠ j} ≃ Fin k) :
    let C := G7ResidualCodes {i // i ∉ Set.range cR}
    let n : C → ℕ := g7ResidualDomain m l r k
    ∃ F : ∀ j, G7ResidualPathData d I (n j),
      ∀ (z : Fin m → K) (hd : eval z d ≠ 0)
        (U : Matrix I P K) (V : Matrix Q I K) (p : P → I) (q : Q → I)
        (rL : SL → P ⊕ Q) (rR : SR → Q ⊕ P)
        (_hp : (U.submatrix p id).det ≠ 0) (_hq : (Vᵀ.submatrix q id).det ≠ 0) (_hVU : V * U = 0)
        (_hA : A.map (g7PathEval d z hd) = (g7StackRows V p).submatrix rL id)
        (_hB : B.map (g7PathEval d z hd) = (g7StackRows Uᵀ q).submatrix rR id)
        (_hRank : (g7StackRows Uᵀ q).rank = Fintype.card SR)
        (_hDet : ((g7StackRows Uᵀ q).submatrix rR cR).det ≠ 0)
        (x : (g7LiteralStacked V p).ker) (y : (g7LiteralStacked Uᵀ q).ker),
        dotProduct x.val y.val = 0 →
        ∃ j : C, G7CodeResidualRead d (F j) z hd x.val y.val := by
  classical
  dsimp only
  let dL := rename (Fin.castAdd l) d
  let dR := rename (Fin.castAdd r) d
  let gL := g7AppendPathMap d l
  let XL := g7AppendedRepresentative d A cL eL
  let YR := g7AppendedRepresentative d B cR eR
  let BR := B.map gL
  have hBR' : IsUnit (BR.submatrix id cR).det := by
    change IsUnit (gL.mapMatrix (B.submatrix id cR)).det
    rw [← gL.map_det]
    exact hBR.map gL
  obtain ⟨F,hP⟩ := g7_finite_paired_slots
    (P := P) (Q := Q) dL BR cR hBR' XL eP
  let H : ∀ j : G7ResidualCodes {i // i ∉ Set.range cR},
      G7ResidualPathData d I (g7ResidualDomain m l r k j)
    | .inl _ => ⟨d,RingHom.id _,0,0⟩
    | .inr (.inl _) => ⟨dL,gL,XL,0⟩
    | .inr (.inr (.inl _)) => ⟨dR,g7AppendPathMap d r,0,YR⟩
    | .inr (.inr (.inr j)) => ⟨(F j).D, ((F j).G).comp gL, (F j).G ∘ XL, (F j).y⟩
  refine ⟨H,?_⟩
  intro z hd U V p q rL rR hp hq hVU hA hB hRank hDet x y hxy
  have hxA : A.map (g7PathEval d z hd) *ᵥ x.val = 0 := by
    have h0 := (g7_stacked_kernel_readback V p _).mp x.property
    rw [hA]
    funext i
    exact congrFun h0 (rL i)
  have hyB : B.map (g7PathEval d z hd) *ᵥ y.val = 0 := by
    have h0 := (g7_stacked_kernel_readback Uᵀ q _).mp y.property
    rw [hB]
    funext i
    exact congrFun h0 (rR i)
  by_cases hxz : x.val = 0 <;> by_cases hyz : y.val = 0
  · refine ⟨.inl (),z,hd,?_,?_,?_⟩
    · exact (funext fun i => map_zero (g7PathEval d z hd)).trans hxz.symm
    · exact (funext fun i => map_zero (g7PathEval d z hd)).trans hyz.symm
    · intro v; rfl
  · obtain ⟨hs,hY⟩ := g7_appended_representative_readback d B cR hBR eR z hd y.val hyB
    refine ⟨.inr (.inr (.inl ())),_,hs,?_,hY,?_⟩
    · exact (funext fun i => map_zero (g7PathEval dR _ hs)).trans hxz.symm
    · intro v
      exact g7_append_path_specialization d z (fun i => y.val (eR.symm i).val) hd v
  · obtain ⟨hs,hX⟩ := g7_appended_representative_readback d A cL hAL eL z hd x.val hxA
    refine ⟨.inr (.inl ()),_,hs,hX,?_,?_⟩
    · exact (funext fun i => map_zero (g7PathEval dL _ hs)).trans hyz.symm
    · intro v
      exact g7_append_path_specialization d z (fun i => x.val (eL.symm i).val) hd v
  · let sL : Fin l → K := fun i => x.val (eL.symm i).val
    let zL : Fin (m+l) → K := fun i => Fin.addCases z sL i
    obtain ⟨ht,hX⟩ := g7_appended_representative_readback d A cL hAL eL z hd x.val hxA
    have hb : BR.map (g7PathEval dL zL ht) = (g7StackRows Uᵀ q).submatrix rR id := by
      rw [← hB]
      ext i j
      exact g7_append_path_specialization d z sL hd (B i j)
    have hx : (x.val ∘ p, V *ᵥ x.val) = 0 := LinearMap.mem_ker.mp x.property
    obtain ⟨j,s,h,hy',hG⟩ := hP zL ht U V p q rR hp hq hVU hb hRank hDet
      (hX.symm ▸ congrArg Prod.snd hx) (hX.symm ▸ congrArg Prod.fst hx)
      (hX.symm ▸ hxz) y (hX.symm ▸ hxy)
    let j' : G7ResidualCodes {i // i ∉ Set.range cR} := .inr (.inr (.inr j))
    refine ⟨j',?_⟩
    let t : Fin ((m+l)+k) → K := Fin.addCases zL s
    have ht' : eval t (F j).D ≠ 0 := h
    change G7CodeResidualRead d
      (⟨(F j).D,(F j).G.comp gL,(F j).G ∘ XL,(F j).y⟩ :
        G7ResidualPathData d I ((m+l)+k)) z hd x.val y.val
    refine ⟨t,ht',?_,hy',?_⟩
    · exact (funext fun i => hG (XL i)).trans hX
    · intro v
      exact (hG (gL v)).trans (g7_append_path_specialization d z sL hd v)

omit [DecidableEq I] [Fintype SL] [DecidableEq SL] [Fintype SR] [DecidableEq SR]
    [DecidableEq P] [DecidableEq Q] in
/-- Exact variable count of the four concrete branches. The two stacked
pivots are precisely the old centre rank sums, so these equivalences
supply the slot arguments of the actual finite family. -/
theorem g7_residual_slot_books
    (cL : Fin (Fintype.card P + Fintype.card Q) ↪ I)
    (cR : Fin (Fintype.card Q + Fintype.card P) ↪ I) :
    let d := Fintype.card I - Fintype.card P - Fintype.card Q
    Nonempty ({i // i ∉ Set.range cL} ≃ Fin d) ∧
    Nonempty ({i // i ∉ Set.range cR} ≃ Fin d) ∧
    ∀ j : {i // i ∉ Set.range cR},
      Nonempty ({v : {i // i ∉ Set.range cR} // v ≠ j} ≃ Fin (d-1)) := by
  classical
  dsimp only
  let d := Fintype.card I - Fintype.card P - Fintype.card Q
  have hL : Fintype.card {i // i ∉ Set.range cL} = d := by
    rw [original_centre_free_slots, Fintype.card_fin]
    dsimp [d]
    omega
  have hR : Fintype.card {i // i ∉ Set.range cR} = d := by
    rw [original_centre_free_slots, Fintype.card_fin]
    dsimp [d]
    omega
  refine ⟨⟨Fintype.equivFinOfCardEq hL⟩,⟨Fintype.equivFinOfCardEq hR⟩,?_⟩
  intro j
  exact ⟨Fintype.equivFinOfCardEq ((g7_offPivot_card j).trans (congrArg (· - 1) hR))⟩

#print axioms g7_four_residual_extensions2018
#print axioms g7_residual_slot_books
end RectangularH3.ThirdG9
