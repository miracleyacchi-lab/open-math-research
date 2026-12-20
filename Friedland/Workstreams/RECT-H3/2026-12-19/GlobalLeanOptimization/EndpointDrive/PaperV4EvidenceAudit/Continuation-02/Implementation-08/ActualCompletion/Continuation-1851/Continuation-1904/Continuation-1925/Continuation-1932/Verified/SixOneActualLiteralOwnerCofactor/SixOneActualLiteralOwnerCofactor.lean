import SixOneActualASourceRank
import SixOneRawOwnerThreeRestrictions
import SixOneLiteralCommonFirstOmission
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function MvPolynomial
open scoped BigOperators
noncomputable section

theorem actualD1_raw_frames_with_literal_cofactor {k s : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (i : Fin 3) (side : Bool)
    (Y : Matrix (Fin (d1ActualK k s (d1ActualPacketTarget (i,side))))
      (Fin (d1ActualM k s (actualD1EvenOwner i))) ℂ) (hY : Surjective Y.mulVec)
    (W : Fin (d1ActualM k s (actualD1EvenOwner i)) → ℂ)
    (hW : W ≠ 0) (hWs : ∑ j,W j=0) :
    let u := actualD1EvenOwner i
    let g := d1ActualPacketTarget (i,side)
    ∃ x : Fin 6 × Fin (3*k+s) × Fin (3*k+s) → ℂ,
      (∀ g', eval x (rawOwnerFrame (B:=Fin (3*k+s)) g').det ≠ 0) ∧
      (∀ r j, ((((rawOwnerFrame g).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) :
          Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (actualD1OwnerRow hk g r)
          (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s)) = Y r j) ∧
      (∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ j,
        eval x (actualD1LiteralRawWeight hk hs i l j) =
          c * W (actualD1SourceOmission hk hs i l (some j))) := by
  classical
  dsimp only
  let u := actualD1EvenOwner i
  let g := d1ActualPacketTarget (i,side)
  let J := Fin (d1ActualM k s u)
  let Nu := ActualD1PivotN k s u
  have hdim : d1ActualM k s u = Nu+2 := by
    have h := d1ActualFullDimensions hk hs u
    have he : u.val%2=0 := by fin_cases i <;> decide
    simpa [Nu,ActualD1PivotN,he] using h
  let e : J ≃ ActualD1PivotRows k s u ⊕ Bool :=
    (finCongr hdim).trans (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (actualD1PivotRowEquiv k s u) finTwoEquiv))
  obtain ⟨e',he'⟩ := literalEvenRemainder_placement e W hW
  let H := LinearMap.toMatrix' (literalEvenRemainder e' W)
  have hH (v : J → ℂ) : H.mulVec v = literalEvenRemainder e' W v :=
    LinearMap.toMatrix'_mulVec _ _
  have honto (v : ActualD1PivotRows k s u → ℂ) : ∃ x : J→ℂ, (∑ j,x j)=0 ∧ H.mulVec x=v := by
    obtain ⟨x,hx,hv⟩ := literalEvenRemainder_onto_zero_sum e' W v
    exact ⟨x,hx,(hH x).trans hv⟩
  have hker (v : J → ℂ) (hv : ∑ j,v j=0) :
      H.mulVec v=0 ↔ ∃ a : ℂ,v=a • W := by
    rw [hH]
    exact literalEvenRemainder_zero_kernel e' W he' hWs v hv
  have hne : Nonempty J := ⟨⟨0,by omega⟩⟩
  obtain ⟨hU,hV⟩ := @literal_common_first_projector_surj J _ hne _ _ H honto
  let lay (v : Fin 6) :=
    (Equiv.sumCongr (actualD1FullRowIndex hk v) (Equiv.refl (Fin (d1ActualM k s v)))).trans
      (actualD1OwnerIndex hk v)
  let col : J ↪ Fin (3*k+s) :=
    (Function.Embedding.inr : J ↪ Fin (d1ActualK k s u) ⊕ J).trans
      (actualD1OwnerIndex hk u).toEmbedding
  have hlabels : u≠u+1 ∧ u≠u+2 ∧ u≠g ∧ u+1≠u+2 ∧ u+1≠g ∧ u+2≠g :=
    (by decide : ∀ (j : Fin 3) (v : Bool),
      actualD1EvenOwner j ≠ actualD1EvenOwner j+1 ∧ actualD1EvenOwner j ≠ actualD1EvenOwner j+2 ∧
      actualD1EvenOwner j ≠ d1ActualPacketTarget (j,v) ∧
      actualD1EvenOwner j+1 ≠ actualD1EvenOwner j+2 ∧
      actualD1EvenOwner j+1 ≠ d1ActualPacketTarget (j,v) ∧
      actualD1EvenOwner j+2 ≠ d1ActualPacketTarget (j,v)) i side
  obtain ⟨x,hdet,hu,hv,hy⟩ := rawOwner_realize_three_restrictions u (u+1) (u+2) g
    hlabels.1 hlabels.2.1 hlabels.2.2.1 hlabels.2.2.2.1 hlabels.2.2.2.2.1 hlabels.2.2.2.2.2
    col (lay (u+1)) (lay (u+2)) (actualD1OwnerIndex hk g)
    (Matrix.of fun a j => commonFirstU H j a) (Matrix.of fun a j => commonFirstV H j a) Y hU hV hY
  refine ⟨x,hdet,hy,?_⟩
  intro l
  let E := actualD1SourceOmission hk hs i l
  let B := literal_common_first_deleted H E
  let row := actualD1PivotRowEquiv k s u
  let a := actualD1OwnerRow (s:=s) hk (u+1) ∘ actualD1FullRowIndex (s:=s) hk (u+1)
  let b := actualD1OwnerRow (s:=s) hk (u+2) ∘ actualD1FullRowIndex (s:=s) hk (u+2)
  let P := actualFullPivotFromFrames x u (u+1) (u+2) a b (col l) (fun j => col (E (some j)))
  have hPB : P = B := by
    ext r j
    rcases r with r|r
    · change linePivot
        (fun q => ((((rawOwnerFrame (u+1)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (a q) (col l))
        (fun q => ((((rawOwnerFrame (u+1)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (a q) (col (E (some j)))) r = _
      have hu' (q : Fin ((d1ActualK k s (u+1)-1)+1)) (j' : J) :
          ((((rawOwnerFrame (u+1)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (a q) (col j') =
          commonFirstU H j' q := hu q j'
      simp only [hu',B,literal_common_first_deleted,Matrix.of_apply,
        E,linePivot,commonFirstU,Fin.cases_zero,Fin.cases_succ,one_mul,mul_one]
      rw [actualD1SourceOmission_none]
    · change linePivot
        (fun q => ((((rawOwnerFrame (u+2)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (b q) (col l))
        (fun q => ((((rawOwnerFrame (u+2)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (b q) (col (E (some j)))) r = _
      have hv' (q : Fin ((d1ActualK k s (u+2)-1)+1)) (j' : J) :
          ((((rawOwnerFrame (u+2)).map (eval x))⁻¹ * (rawOwnerFrame u).map (eval x)) : Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (b q) (col j') =
          commonFirstV H j' q := hv q j'
      simp only [hv',B,literal_common_first_deleted,Matrix.of_apply,
        E,linePivot,commonFirstV,Fin.cases_zero,Fin.cases_succ,one_mul,mul_one]
      rw [actualD1SourceOmission_none]
  have ⟨hB,hBk⟩ := literal_common_first_deleted_onto_kernel H W E hWs honto hker
  let ww j := W (E (some j))
  have hww : ww ≠ 0 := by
    intro he
    apply hW
    have ht (j) : W (E (some j)) = 0 := congrFun he j
    have hz : W (E none) = 0 := by
      rw [← E.sum_comp,Fintype.sum_option,Finset.sum_eq_zero (fun j _ => ht j),add_zero] at hWs
      exact hWs
    funext j
    obtain ⟨q,rfl⟩ := E.surjective j
    cases q with
    | none => exact hz
    | some j => exact ht j
  have hsurj : Surjective (P.submatrix row id).mulVec := by
    intro v
    obtain ⟨z,hz⟩ := hB (v ∘ row.symm)
    refine ⟨z,?_⟩
    funext j
    change P.mulVec z (row j) = _
    rw [hPB,hz,Function.comp_apply,row.symm_apply_apply]
  have hzero : (P.submatrix row id).mulVec ww=0 := by
    have h := (hBk ww).mpr ⟨1,(one_smul ℂ ww).symm⟩
    funext j
    change P.mulVec ww (row j) = _
    rw [hPB,h]
    rfl
  obtain ⟨c,hc,he⟩ := rawEvenWeight_agrees_local_line x u (u+1) (u+2) a b
    (col l) (fun j => col (E (some j))) row (hdet (u+1)) (hdet (u+2)) hsurj ww hww hzero
  exact ⟨c,hc,fun j => congrFun he j⟩
end
end RectangularH3.FirstAxes.SixOne
