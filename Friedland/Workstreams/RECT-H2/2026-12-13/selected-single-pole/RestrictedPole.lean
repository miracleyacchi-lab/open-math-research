import ResearchVerification.Friedland.RectH2.AlignedSingleProduct
namespace ResearchVerification.Friedland.RectH2.AlignedSingleProduct
open Matrix Module LocalParameters ActualPathBlocks WeightedMoments ActualSupportRank
  ActualGenericCompletion PolynomialRightChart RegularRightChart
variable {A G B D : Type} [Fintype A] [Fintype G] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq G] [DecidableEq B] [DecidableEq D]
variable {F E : Type} [Fintype F] [Fintype E]
local notation "s" => (binaryLength (A:=A) (G:=G))
local notation "t" => (binaryLength (A:=B) (G:=D))

/-- Restrict the original product to a rectangular set of independent
output coordinates. No surjectivity on the discarded coordinates is needed. -/
theorem restricted_pole (f : G → A) (l : F → G) (r : E → B) (h : E → D)
    (hf : Function.Injective (f ∘ l)) (hr : Function.Injective r)
    (hh : Function.Injective h) (lam : ℂ) (hlam : lam≠0) :
    ∃ p : Param t → ℂ,MvPolynomial.eval p (regularPolePoly t lam)≠0 ∧
      finrank ℂ (LinearMap.ker
        (actualPoleRepair s t (alignedLeft f) lam p)) ≤
      Fintype.card A*Fintype.card D-Fintype.card F*Fintype.card E := by
  classical
  let M : Matrix B D ℂ := fun b d => if ∃ i, r i=b ∧ h i=d then 1 else 0
  have hMr (e : E) (d : D) : M (r e) d=if d=h e then 1 else 0 := by
    have he : (∃ i, r i=r e ∧ h i=d) ↔ d=h e := by
      constructor
      · rintro ⟨i,hi,hd⟩
        rw [←hd,hr hi]
      · exact fun hd => ⟨e,rfl,hd.symm⟩
    simp only [M,he]
  obtain ⟨p,hp,hM⟩ := exists_regular_right_pole lam hlam M
  let R := actualPoleRepair s t (alignedLeft f) lam p
  let P : (G × Input t → ℂ) →ₗ[ℂ] (F × E → ℂ) :=
    { toFun := fun Y q => Y (l q.1,highInput (G:=D) (r q.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective (P.comp R) := by
    intro Y
    let Z (a : A) (d : D) : ℂ :=
      if hq : ∃ q : F × E,(f (l q.1),h q.2)=(a,d) then Y (Classical.choose hq) else 0
    have hZ (g : F) (b : E) : Z (f (l g)) (h b)=Y (g,b) := by
      have hex : ∃ q : F × E,(f (l q.1),h q.2)=(f (l g),h b) := ⟨(g,b),rfl⟩
      dsimp only [Z]
      rw [dif_pos hex]
      have he := Classical.choose_spec hex
      have hq : Classical.choose hex=(g,b) :=
        Prod.ext (hf (congrArg Prod.fst he)) (hh (congrArg Prod.snd he))
      rw [hq]
    let X := floorZeroResidual (G:=G) (B:=B) Z
    refine ⟨X,?_⟩
    funext q
    rcases q with ⟨g,b⟩
    change (alignedLeft f*X.val*actualPoleMoment t p lam) (l g)
      (highInput (G:=D) (r b))=Y (g,b)
    rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single (highInput (G:=G) (f (l g)))]
    · rw [show alignedLeft f (l g) (highInput (G:=G) (f (l g)))=1 from if_pos rfl]
      change (1:ℂ)*(X.val*actualPoleMoment t p lam)
        (highInput (G:=G) (f (l g))) (highInput (G:=D) (r b))=_
      rw [one_mul,Matrix.mul_apply,Fintype.sum_sigma,Fintype.sum_sum_type]
      change ((∑ c : B,∑ i : Fin 2,(0:ℂ)*
        actualPoleMoment t p lam ⟨.inl c,i⟩ (highInput (G:=D) (r b)))+
        (∑ d : D,∑ i : Fin 1,Z (f (l g)) d*
          actualPoleMoment t p lam ⟨.inr d,i⟩ (highInput (G:=D) (r b))))=_
      simp only [zero_mul,Finset.sum_const_zero,zero_add,Fin.sum_univ_one]
      have he (d : D) :
          actualPoleMoment t p lam (lowOutput (A:=B) d)
            (highInput (G:=D) (r b))=if d=h b then 1 else 0 := (hM (r b) d).trans (hMr b d)
      simp_rw [he]
      rw [Finset.sum_eq_single (h b)]
      · simpa only [ite_true,mul_one] using hZ g b
      · intro d _ hd
        simp [hd]
      · simp
    · intro i _ hi
      simp [alignedLeft,hi]
    · simp
  have hR := (P.comp R).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,
    Module.finrank_fintype_fun_eq_card,Fintype.card_prod,
    floor_zero_residual_dimension] at hR
  refine ⟨p,hp,?_⟩
  have hle : LinearMap.ker R ≤ LinearMap.ker (P.comp R) := by
    intro X hX
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hX,map_zero]
  exact le_trans (Submodule.finrank_mono hle) (by rw [←hR, Nat.add_sub_cancel_left])

#print axioms restricted_pole
end ResearchVerification.Friedland.RectH2.AlignedSingleProduct
