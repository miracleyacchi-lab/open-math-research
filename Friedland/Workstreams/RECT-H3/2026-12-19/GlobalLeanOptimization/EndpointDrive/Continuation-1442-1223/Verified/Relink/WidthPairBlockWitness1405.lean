import WidthPairWitness1405
import WidthRowVariation1405
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

/-- Actual matrix witness for one matched pair. The paper's omega
variation is used to avoid cancellation of the first-order coefficient;
instead of choosing rational kernel/conormal pivots globally we certify
the single polynomial two-row block. Its exact rank is then an open
condition on the original raw variables. -/
theorem pair_block_witness1405 {E A B C : Type}
    [Fintype E] [Fintype A] [Fintype B] [Fintype C] [DecidableEq E] [DecidableEq A]
    (f g : E→A) (hfg : ∀ e,f e≠g e) (s : A→ℂ) (hs : Function.Injective s)
    (i l : A) (sec : E)
    (hi : edgeInc1405 f g i sec) (hl : ¬edgeInc1405 f g l sec)
    (hNo : ∀ e, ¬(edgeInc1405 f g i e ∧ edgeInc1405 f g l e))
    {k a b c : ℕ} (ha : Fintype.card A=a)
    (hb : Fintype.card (Unit⊕B)=b) (hc : Fintype.card C=c)
    (hBC : b≤c) (hkB : k+1≤b) (hSpan : b+1≤2*k) (hSum : b+c-2*k=a-1)
    (hdH : Fintype.card {e // edgeInc1405 f g i e}=k+1)
    (hdL : Fintype.card {e // edgeInc1405 f g l e}=k) :
    ∃ v : WidthRaw E A (Unit⊕B) C→ℂ,
      Function.Surjective ((secPairBlock1405 f g s i l sec).map (eval v)).mulVec := by
  classical
  let inc:=edgeInc1405 f g
  obtain ⟨v,hH,hL,u,hu,⟨j,hj⟩,q,hq,hqy,ω,bH,bL,hBH,hBL,hB1⟩:=
    pair_witness1405 f g s hs i l sec hi hl hNo ha hb hc hBC hkB hSpan hSum hdH hdL
  let e : {e // inc i e}:=⟨sec,hi⟩
  let r : ℂ:=(s (otherEnd1405 f g i sec)-s l)/(s (otherEnd1405 f g i sec)-s i)
  have hOther : otherEnd1405 f g i sec≠l := by
    intro h
    apply hl
    unfold edgeInc1405
    unfold otherEnd1405 at h
    split at h
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  have hR : r≠0 := by
    apply div_ne_zero
    · exact sub_ne_zero.mpr (fun h=>hOther (hs h))
    · exact sub_ne_zero.mpr (fun h=>otherEnd_distinct1405 f g hfg i e (hs h))
  let α := variationWeight1405 s i j.val u
  have hα : α≠0 := by
    rw [show α=variationWeight1405 s i j.val u by rfl,high_variation_weight1405 s i j u]
    exact mul_ne_zero (sub_ne_zero.mpr (fun h=>j.property (hs h))) hj
  let Y := securedYVec1405 v sec
  let Z := securedZVec1405 v sec
  let β := dotProduct q Y
  let γ := dotProduct q Z
  have hβ : β≠0 := hqy
  let A0 := (r*u (.inl e))*β+(r*u (.inr (.inl e)))*γ
  let A1 := -(r*α*β)
  have hA1 : A1≠0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hR hα) hβ)
  let t : ℂ:=if A0=0 then 1 else 0
  have hNon : A0+t*A1≠0 := by
    by_cases h : A0=0 <;> simp [t,h,hA1]
  let w := varyU1302 v j.val ω t
  let H := (activeRowMatrix1338 inc s i).map (eval w)
  let M := (activeRowMatrix1338 inc s l).map (eval w)
  let D := (secDerivative1405 f g s i l sec).map (eval w)
  let u' := u-(t*α)•liftYBank1405 bH
  have hu' : H.mulVec u'=0 := by
    have h := active_row_vary_compensate1405 inc s i j.val v ω t u bH hBH
    exact h.trans hu
  have hH' : Function.Surjective H.mulVec := by
    intro x
    obtain ⟨z,hz⟩:=hH x
    refine ⟨z-(t*variationWeight1405 s i j.val z)•liftYBank1405 bH,?_⟩
    exact (active_row_vary_compensate1405 inc s i j.val v ω t z bH hBH).trans hz
  let L0 := (activeRowMatrix1338 inc s l).map (eval v)
  let Y0 : Matrix (RowIndex (Unit⊕B) C) Unit ℂ:=Matrix.of (fun x _=>Y x)
  have hAug0 : Function.Surjective (Matrix.fromCols L0 Y0).mulVec := by
    have hM : (Matrix.fromCols (activeRowMatrix1338 inc s l)
        (securedYColumn1302 sec)).map (eval v)=Matrix.fromCols L0 Y0 := by
      change _ = Matrix.fromCols L0 (Matrix.of (fun j (_:Unit)=>securedYVec1405 v sec j))
      rw [←securedYColumn_eval1405 v sec]
      ext a (j|j) <;> rfl
    rwa [hM] at hL
  have hAug : Function.Surjective (Matrix.fromCols M Y0).mulVec := by
    intro x
    obtain ⟨z,hz⟩:=hAug0 x
    rw [Matrix.fromCols_mulVec] at hz
    let z0 := z ∘ Sum.inl
    refine ⟨Sum.elim (z0-(t*variationWeight1405 s l j.val z0)•liftYBank1405 bL)
        (z ∘ Sum.inr),?_⟩
    rw [Matrix.fromCols_mulVec]
    change M.mulVec (z0-(t*variationWeight1405 s l j.val z0)•liftYBank1405 bL)+
        Y0.mulVec (z ∘ Sum.inr)=x
    rw [active_row_vary_compensate1405 inc s l j.val v ω t z0 bL hBL]
    exact hz
  have hω : dotProduct q (Sum.elim ω (fun _=>0))=0 := by
    have h := active_y_bank_read1405 inc s l v bL
    rw [hBL] at h
    rw [←h,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hq,zero_dotProduct]
  have hq' : Mᵀ.mulVec q=0 := by
    funext z
    have h := active_row_vary1405 inc s l j.val v ω t
      (Pi.single z (1:ℂ))
    have hh:=congrArg (dotProduct q) h
    rw [dotProduct_add,dotProduct_smul,hω,smul_zero,add_zero] at hh
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hq,zero_dotProduct] at hh
    simpa [dotProduct_single_one] using hh
  have hDq : dotProduct q (D.mulVec u')≠0 := by
    have h := sec_derivative_mulVec1405 f g s i l sec hi w u'
    change D.mulVec u'=_ at h
    rw [h,securedYVec_vary1405,securedZVec_vary1405,dotProduct_add,dotProduct_smul,dotProduct_smul]
    have hB' : u' (.inl e)=u (.inl e)-t*α := by
      simp [u',liftYBank1405,hB1,smul_eq_mul,e]
    have hC' : u' (.inr (.inl e))=u (.inr (.inl e)) := by
      simp [u',liftYBank1405]
    change (r*u' (.inl e))*β+(r*u' (.inr (.inl e)))*γ≠0
    rw [hB',hC']
    convert hNon using 1
    dsimp [A0,A1]
    ring
  have hRepair := replace_low_column1405 M Y (D.mulVec u') q hAug hq' hDq
  have hBlock := pair_block_surj1405 H D M hH' u' hu' hRepair
  refine ⟨w,?_⟩
  have hMap : (secPairBlock1405 f g s i l sec).map (eval w)=
      Matrix.fromBlocks H 0 D M := by
    exact sec_pair_block_eval1405 f g s i l sec w
  rw [hMap]
  exact hBlock

#print axioms pair_block_witness1405
end RectangularH3.WidthStep
