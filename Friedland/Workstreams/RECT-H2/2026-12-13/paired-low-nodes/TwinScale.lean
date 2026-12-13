import ScaleActual
import TwinLinear
namespace ResearchVerification.Friedland.RectH2.PoleCompression.Twin
open Matrix Module WeightedMoments AlignedSingleProduct PolynomialRightChart ActualSupportRank ActualGenericCompletion
noncomputable section
set_option maxHeartbeats 2200000
variable {u d k : ℕ}

def common (c : Fin u → Fin d) (f h : Fin k → Fin u) (t : Fin k → Fin d)
    (b : Fin u) (l : Fin d) : ℂ :=
  if l=c b ∨ ∃ j,(b=f j ∨ b=h j) ∧ l=t j then 1 else 0

def weight (lam : Fin 3 → ℂ) (s z w : ℂ) (i : Fin 3) : ℂ :=
  if i=0 then 1 else (if i=1 then 1 else w) /
   (ratio (lam 0) (lam i) z - ratio (lam 0) (lam i) s)

theorem weight_ne (lam : Fin 3 → ℂ) (hi : Function.Injective lam)
    (s z w : ℂ) (he : z≠s) (hs : ∀ i,s≠lam i) (hz : ∀ i,z≠lam i)
    (hw : w≠0) (i : Fin 3) : weight lam s z w i≠0 := by
  unfold weight
  split
  · exact one_ne_zero
  next hn =>
    exact div_ne_zero (by split <;> first | exact one_ne_zero | exact hw)
      (sub_ne_zero.mpr (ratio_ne _ _ _ _ (hi.ne (Ne.symm hn)) he (hz i) (hs i)))

theorem weights (lam : Fin 3 → ℂ) (hi : Function.Injective lam) (hn : ∀ i,lam i≠0)
    (c : Fin u → Fin d) (hc : Function.Injective c)
    (f h : Fin k → Fin u) (hf : Function.Injective f) (hh : Function.Injective h)
    (hfh : ∀ i j,f i≠h j) (t : Fin k → Fin d) (ht : Function.Injective t)
    (hct : ∀ i j,c i≠t j) :
    ∃ p : Param (paths (Fin u) (Fin d)) → ℂ,
      MvPolynomial.eval p (jointRegular (paths (Fin u) (Fin d)) lam)≠0 ∧
      let N := fun i => across (actualPoleMoment (paths (Fin u) (Fin d)) p (lam i))
      (∀ b v,N 0 (c v) b=if b=v then 1 else 0) ∧
      (∀ b j,diff c f h t (fun l => N 0 l b) j=0) ∧
      (∀ i : Fin 3,i≠0 → ∀ b j,diff c f h t (fun l => N i l (f b)) j=
        if b=j then 1 else 0) ∧
      (∀ i : Fin 3,i≠0 → ∀ b j,diff c f h t (fun l => N i l (h b)) j=
        if b=j then (if i=1 then 1 else 2) else 0) := by
  classical
  obtain ⟨v,hv,hv0,hvl⟩ := JointEvaluationChart.extend_nodes (J:=Fin d) lam hi hn
  let z : Fin d → ℂ := fun l => v (.inr l)
  have hz : Function.Injective z := fun _ _ e => Sum.inr.inj (hv e)
  have hz0 (l) : z l ≠ 0 := hv0 _
  have hl (l i) : z l ≠ lam i := by
    intro e
    have eq := hv (show v (.inr l)=v (.inl i) from e.trans (hvl i).symm)
    cases eq
  have sel (b : Fin u) : ∃ S : Fin 3 → ℂ, S 0=1 ∧ (∀ i,S i ≠ 0) ∧
      (∀ j, b=f j → S = weight lam (z (c b)) (z (t j)) 1) ∧
      (∀ j, b=h j → S = weight lam (z (c b)) (z (t j)) 2) := by
    by_cases e : ∃ j,b=f j
    · obtain ⟨j,rfl⟩ := e
      exact ⟨_,by simp [weight], weight_ne lam hi _ _ 1 (hz.ne (hct (f j) j).symm) (hl _) (hl _)
          one_ne_zero,fun i he => by rw [hf he],fun i he => (hfh j i he).elim⟩
    by_cases e' : ∃ j,b=h j
    · obtain ⟨j,rfl⟩ := e'
      exact ⟨_,by simp [weight], weight_ne lam hi _ _ 2 (hz.ne (hct (h j) j).symm) (hl _) (hl _)
          (by norm_num),fun i he => (e ⟨i,he⟩).elim,fun i he => by rw [hh he]⟩
    exact ⟨fun _ => 1,rfl,fun _ => one_ne_zero,fun i he => (e ⟨i,he⟩).elim,
      fun i he => (e' ⟨i,he⟩).elim⟩
  choose S hS0 hS hSf hSh using sel
  obtain ⟨p,hp,hN⟩ := scale_actual lam hi hn z hz hz0 hl S hS (common c f h t)
  let N := fun i => across (actualPoleMoment (paths (Fin u) (Fin d)) p (lam i))
  have ha (b v) : common c f h t b (c v)=if b=v then 1 else 0 := by
    simp [common,hct,hc.eq_iff,eq_comm (a:=v) (b:=b)]
  have hb (b j) : common c f h t b (t j)=if b=f j ∨ b=h j then 1 else 0 := by
    simp [common,fun i j => (hct i j).symm,ht.eq_iff]
  have h0 (l b) : N 0 l b = common c f h t b l := by
    rw [show N 0 l b = _ from hN 0 l b,hS0,ratio,div_self (sub_ne_zero.mpr (hl _ _)),one_mul,one_mul]
  refine ⟨p,hp,fun b v => (h0 _ _).trans (ha _ _),?_,?_,?_⟩
  · intro b j
    change diff c f h t (fun l => N 0 l b) j=0
    rw [diff,h0,h0,h0,ha,ha,hb]
    by_cases e : b=f j
    · subst b;simp [hfh]
    · simp [e]
  · intro i hi0 b j
    simp only [diff,hN,ha,hb,hfh,hf.eq_iff,or_false,if_false,mul_zero,sub_zero]
    split
    next he =>
      subst j
      rw [hSf _ b rfl]
      have e := ratio_ne _ _ _ _ (hi.ne (Ne.symm hi0)) (hz.ne (hct (f b) b).symm) (hl _ i) (hl _ i)
      simp only [weight,hi0,if_false,ite_self,mul_one]
      rw [← mul_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr e)]
    next => simp
  · intro i hi0 b j
    have hrev (i j) := (hfh j i).symm
    simp only [diff,hN,ha,hb,hrev,hh.eq_iff,false_or,if_false,mul_zero,sub_zero]
    split
    next he =>
      subst j
      rw [hSh _ b rfl]
      have e := ratio_ne _ _ _ _ (hi.ne (Ne.symm hi0)) (hz.ne (hct (h b) b).symm) (hl _ i) (hl _ i)
      simp only [weight,hi0,if_false,mul_one]
      rw [← mul_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr e)]
    next => simp
end
end ResearchVerification.Friedland.RectH2.PoleCompression.Twin
