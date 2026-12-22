import X2ActualNoneReceiverSource0225
import X2CotypeTargetIntersection1949

namespace RectangularH3.X2
open Matrix MvPolynomial Module Submodule LinearMap
open scoped BigOperators

variable {K B T J A D U E H N V₁ V₂ V₃ Ω : Type} [Field K] [Infinite K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T]
  [Fintype N] [DecidableEq N] [Fintype A] [Fintype D] [IsEmpty D]
  [Fintype U] [Fintype E] [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
local notation "F" => (B ⊕ T)
local notation "CN" => ((N ↪ (V₃ ⊕ V₁)) × (V₃⊕V₁))
local notation "CO" => ((N ↪ (V₃ ⊕ V₂)) × (V₃⊕V₂))
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E H CN CO V₃

/-- Realize a fully unpointed receiver on the actual original point x.
The original extra roster may be empty; the D block is empty, so no site
is chosen to play a fictitious star. The original target intersections
and actual owner span are read in the same coefficient evaluation. -/
theorem x2_actual_none_receiver_target0225
    (s d : F→K) (z : F→J→K) (anchor : K)
    (e : F ≃ A ⊕ (D ⊕ U) ⊕ E) (hBasic : Fintype.card A≤Fintype.card B)
    (Own : Matrix N V₃ (MvPolynomial Ω K))
    (Next : Matrix N V₁ (MvPolynomial Ω K))
    (Out : Matrix N V₂ (MvPolynomial Ω K)) (x : Ω→K) :
    let Ug := (Own.map (eval x)).mulVecLin.range
    let UN := (Next.map (eval x)).mulVecLin.range
    let UO := (Out.map (eval x)).mulVecLin.range
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    Ug ⊔ UN=⊤ → Ug ⊔ UO=⊤ → Disjoint (Ug⊓UN) (Ug⊓UO) →
    Fintype.card A=finrank K Ug+finrank K UN-finrank K (N→K) →
    Fintype.card (D⊕U)=finrank K Ug+finrank K UO-finrank K (N→K) →
    finrank K Ug=Fintype.card F →
    ∃ v : Slot→K,
      let Jg := (cotypeStarlessOwnerFrame2253 v e NB OB (Own.map (eval x))).mulVecLin
      Function.Injective Jg ∧ Jg.range=Ug ∧ (cotypeStarlessOwnerSource2253 v e).det≠0 ∧
      (∀ l,v (.slope l)=s l) ∧ (∀ l,v (.speed l)=d l) ∧
      (∀ l j,v (.third l j)=z l j) ∧ v .anchor=anchor := by
  classical
  intro Ug UN UO NB OB hn ho hdis ha hd hm
  obtain ⟨t,hs,hsl,hsp,hz,hAnc⟩ :=
    x2_actual_none_receiver_source0225 (H:=H) (N:=N) (V₁:=V₁) (V₂:=V₂) (V₃:=V₃)
      s d z anchor e hBasic
  have he : finrank K Ug=Fintype.card A+Fintype.card (D⊕U)+Fintype.card E := by
    rw [hm,Fintype.card_congr e]
    simp only [Fintype.card_sum,Nat.add_assoc]
  obtain ⟨c,hc,hN,hO,hE⟩ :=
    x2_cotype_target_intersection1949 Ug UN UO hdis hn ho ha hd he
  have hNB : NB.mulVecLin.range=Ug⊓UN := cotype_physical_target_point1419 Own Next x hn
  have hOB : OB.mulVecLin.range=Ug⊓UO := cotype_physical_target_point1419 Own Out x ho
  have hN' (u : A) : c (.inl u) ∈ NB.mulVecLin.range := hNB.symm ▸ hN u
  have hO' (u : D⊕U) : c (.inr (.inl u)) ∈ OB.mulVecLin.range := hOB.symm ▸ hO u
  choose a ha' using hN'
  choose b hb' using hO'
  choose r hr' using hE
  let X : Matrix CN A K := fun i j => a j i
  let Y : Matrix CO (D⊕U) K := fun i j => b j i
  let Z : Matrix V₃ E K := fun i j => r j i
  let v := x2SetCotypeOwnerTarget1444 t X Y Z
  let S := cotypeStarlessOwnerSource2253 t e
  let M := (cotypeTarget1419 NB OB (Own.map (eval x)) X Y Z).submatrix _root_.id e
  have hcol (j : F) : M.col j=c (e j) := by
    funext i
    change cotypeTarget1419 NB OB (Own.map (eval x)) X Y Z i (e j)=c (e j) i
    rcases e j with (l|(l|l))
    · exact congrFun (ha' l) i
    · exact congrFun (hb' l) i
    · exact congrFun (hr' l) i
  have hM : Function.Injective M.mulVec := Matrix.mulVec_injective_iff.mpr (by
    rw [funext hcol]
    exact hc.comp e e.injective)
  have hS : Function.Injective S.adjugate.mulVec := by
    intro u v huv
    have h' := congrArg S.mulVec huv
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
      Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.one_mulVec] at h'
    exact smul_right_injective _ hs h'
  let Jg := (cotypeStarlessOwnerFrame2253 v e NB OB (Own.map (eval x))).mulVecLin
  have hI : Function.Injective Jg := by
    change Function.Injective (M*S.adjugate).mulVec
    intro y w h
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at h
    exact hS (hM h)
  have hOwn (j : F) : M.col j ∈ Ug := by
    rw [hcol]
    rcases e j with (l|(l|l))
    · exact (hN l).1
    · exact (hO l).1
    · exact ⟨r l,hr' l⟩
  have hVec (w : F→K) : M.mulVec w = ∑ j,w j • M.col j := by
    funext i
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.col,Matrix.transpose_apply,mul_comm]
  have hR : Jg.range≤Ug := by
    rintro _ ⟨w,rfl⟩
    change (M*S.adjugate).mulVec w ∈ Ug
    rw [←Matrix.mulVec_mulVec,hVec]
    exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (hOwn j))
  have hDim : finrank K Jg.range=finrank K Ug := by
    rw [LinearMap.finrank_range_of_inj hI,Module.finrank_fintype_fun_eq_card,hm]
  exact ⟨v,hI,Submodule.eq_of_le_of_finrank_le hR hDim.ge,hs,hsl,hsp,hz,hAnc⟩

#print axioms x2_actual_none_receiver_target0225
end RectangularH3.X2
