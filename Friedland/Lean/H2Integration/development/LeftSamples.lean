import SharedRect


/-! Shared-pole prescription in the low direction. Two possible marked
nodes per assigned low group suffice. If the cubic evaluations lie in
the first span, switch ONE node with nonzero residue. Uniqueness for the
union forces that residue to vanish, a contradiction. -/
namespace ResearchVerification.Friedland.RectH2.CommonFloor
open AllocatedInterpolation
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
variable {L P:Type} [Fintype L] [Fintype P]

def affineCauchy (z:L→ℂ) (lam:P→ℂ) (f:P→ℂ) : Prop :=
  ∃ (c:ℂ) (a:L→ℂ),∀ j,c+∑ i,a i*(z i-lam j)⁻¹=f j

theorem change_marker (z:L→ℂ) (lam:P→ℂ)
    (hz:Function.Injective z) (hl:Function.Injective lam)
    (hd:∀ i j,z i≠lam j) (hc:Fintype.card L+1<Fintype.card P)
    (f:P→ℂ) (c:ℂ) (a:L→ℂ) (he:∀ j,c+∑ i,a i*(z i-lam j)⁻¹=f j)
    (i:L) (ha:a i≠0) (u:ℂ) (hu:∀ k,u≠z k) (hw:∀ j,u≠lam j)
    [DecidableEq L] :
    ¬affineCauchy (Function.update z i u) lam f := by
  rintro ⟨b,v,hv⟩
  let Z:Option L→ℂ:=fun k => match k with
    | none => u
    | some t => z t
  have hi:Function.Injective Z:=by
    rintro (_|k) (_|l) h
    · rfl
    · exact (hu l h).elim
    · exact (hu k h.symm).elim
    · exact congrArg some (hz h)
  have hn (k:Option L) (j:P):Z k≠lam j:=by
    cases k with
    | none => exact hw j
    | some t => exact hd t j
  let A:Option L→ℂ:=fun k => match k with
    | none => -v i
    | some t => a t-(if t=i then 0 else v t)
  have eq (j:P):c-b+∑ t,A t*(Z t-lam j)⁻¹=0:=by
    have hv' : (∑ t,v t*(Function.update z i u t-lam j)⁻¹) =
        (∑ t,(if t=i then 0 else v t)*(z t-lam j)⁻¹)+v i*(u-lam j)⁻¹:=by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun t => (if t=i then 0 else v t)*(z t-lam j)⁻¹)
          (Finset.mem_univ i)]
      simp only [Function.update_self,if_true,zero_mul,add_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have hti:= (Finset.mem_erase.mp ht).1
      rw [Function.update_of_ne hti,if_neg hti]
    have ht:=hv j
    rw [hv'] at ht
    rw [Fintype.sum_option]
    simp only [A,Z,sub_mul,Finset.sum_sub_distrib,neg_mul]
    linear_combination (he j) - ht
  have hs:=constant_residues_zero Z lam hi hl hn
    (by rw [Fintype.card_option];exact hc) (c-b) A eq
  apply ha
  simpa [A] using hs.2 (some i)

theorem two_markers (z:L→Bool→ℂ) (lam:P→ℂ) (f:P→ℂ)
    (hz:Function.Injective (fun t:L × Bool => z t.1 t.2))
    (hl:Function.Injective lam) (hd:∀ i b j,z i b≠lam j)
    (hc:Fintype.card L+1<Fintype.card P) (hf:Function.Injective f) :
    ∃ s:L→Bool, ¬affineCauchy (fun i => z i (s i)) lam f := by
  classical
  let x:=fun i => z i false
  by_cases h:affineCauchy x lam f
  · obtain ⟨c,a,he⟩:=h
    have ha:∃ i,a i≠0:=by
      by_contra! h0
      have hv (j:P):c=f j:=by simpa [h0] using he j
      have ht:Subsingleton P:=⟨fun i j => hf ((hv i).symm.trans (hv j))⟩
      have hu:=Fintype.card_le_one_iff_subsingleton.mpr ht
      omega
    obtain ⟨i,hi⟩:=ha
    have hx:Function.Injective x:=by
      intro j k heq
      have hs:(j,false)=(k,false):=hz heq
      exact congrArg Prod.fst hs
    have hu (k:L):z i true≠x k:=by
      intro ht
      have hs:(i,true)=(k,false):=hz ht
      exact Bool.noConfusion (congrArg Prod.snd hs)
    refine ⟨fun t => if t=i then true else false,?_⟩
    have hs : (fun t => z t (if t=i then true else false))=Function.update x i (z i true):=by
      funext t
      by_cases ht:t=i
      · subst t;simp
      · rw [Function.update_of_ne ht,if_neg ht]
    rw [hs]
    exact change_marker x lam hx hl (fun j => hd j false) hc f c a he i hi (z i true) hu (hd i true)
  · exact ⟨fun _ => false,h⟩

def mixedEvaluation (z:L→ℂ) (lam f:P→ℂ) :
    (Unit ⊕ (Unit ⊕ L)→ℂ) →ₗ[ℂ] (P→ℂ) where
  toFun v j := v (.inl ())*f j+interpolation z lam (fun t => v (.inr t)) j
  map_add' v w:=by
    funext j
    change (v (.inl ())+w (.inl ()))*f j+
      interpolation z lam ((fun t => v (.inr t))+(fun t => w (.inr t))) j=_
    rw [add_mul,map_add]
    simp only [Pi.add_apply]
    ring
  map_smul' c v:=by
    funext j
    change (c*v (.inl ()))*f j+interpolation z lam (c • fun t => v (.inr t)) j=_
    rw [map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem mixed_surjective (z:L→ℂ) (lam f:P→ℂ)
    (hz:Function.Injective z) (hl:Function.Injective lam) (hd:∀ i j,z i≠lam j)
    (hc:Fintype.card P=Fintype.card L+2) (hf:¬affineCauchy z lam f) :
    Function.Surjective (mixedEvaluation z lam f) := by
  let M:=mixedEvaluation z lam f
  have hi:Function.Injective M:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    let r:=v (.inl ())
    let c:=v (.inr (.inl ()))
    let a:=fun i => v (.inr (.inr i))
    have he (j:P):r*f j+(c+∑ i,a i*(z i-lam j)⁻¹)=0:=
      congrFun (LinearMap.mem_ker.mp hv) j
    have hr:r=0:=by
      by_contra hn
      apply hf
      refine ⟨-r⁻¹*c,fun i => -r⁻¹*a i,?_⟩
      intro j
      simp only [mul_assoc]
      rw [← Finset.mul_sum,← mul_add,eq_neg_of_add_eq_zero_left
        ((add_comm _ _).trans (he j)),neg_mul_neg,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    have h0:=constant_residues_zero z lam hz hl hd (by omega) c a (by simpa [hr] using he)
    have hv0:v=0:=by
      funext t
      rcases t with ⟨⟩|⟨⟩|i
      · exact hr
      · exact h0.1
      · exact h0.2 i
    rw [hv0]
    exact Submodule.zero_mem _
  change Function.Surjective M
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hi]
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_sum,Fintype.card_unit]
  omega

#print axioms change_marker
#print axioms two_markers
#print axioms mixed_surjective
end
end ResearchVerification.Friedland.RectH2.CommonFloor

namespace ResearchVerification.Friedland.RectH2.CommonFloor
open AllocatedInterpolation
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 6700
variable {L P:Type} [Fintype L] [Fintype P]

/-- One marked node in each group. The chosen nodes work for all target
vectors, and therefore for all rows of the left matrix at the same time. -/
theorem one_per_group (z:L→Bool→ℂ) (lam:P→ℂ)
    (hz:Function.Injective (fun t:L × Bool => z t.1 t.2))
    (hl:Function.Injective lam) (hd:∀ i b j,z i b≠lam j)
    (hc:Fintype.card P=Fintype.card L+2) (hf:Function.Injective (fun i => lam i^3)) :
    ∃ s:L→Bool, ∀ y:P→ℂ, ∃ (a c:ℂ) (v:L→ℂ),
      ∀ j, a*lam j^3+(c+∑ i,v i*(z i (s i)-lam j)⁻¹)=y j := by
  obtain ⟨s,hs⟩:=two_markers z lam _ hz hl hd (by omega) hf
  have hz':Function.Injective (fun i => z i (s i)):=by
    intro j k he
    have he':(j,s j)=(k,s k):=hz he
    exact congrArg Prod.fst he'
  refine ⟨s,?_⟩
  intro y
  obtain ⟨v,hv⟩:=mixed_surjective _ _ _ hz' hl (fun i => hd i (s i)) hc hs y
  exact ⟨v (.inl ()),v (.inr (.inl ())),fun i => v (.inr (.inr i)),fun j => congrFun hv j⟩

abbrev PairInput := Bool ⊕ (Bool × Bool)
abbrev Three := Fin 3
def pairEval (z:Bool→ℂ) (lam t:Three→ℂ) :
    (PairInput→ℂ) →ₗ[ℂ] (Bool × Three→ℂ) where
  toFun v x := v (.inr (x.1,false))+v (.inr (x.1,true))*t x.2+
    (v (.inl false)+v (.inl true)*t x.2)*(z x.1-lam x.2)⁻¹
  map_add' u v:=by funext i;simp only [Pi.add_apply];ring
  map_smul' c u:=by funext i;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

theorem affine_zero (t:Three→ℂ) (hi:Function.Injective t)
    (c d:ℂ) (h:∀ j,c+d*t j=0) : c=0 ∧ d=0 := by
  have hd:d*(t 0-t 1)=0:=by linear_combination h 0-h 1
  have hz: d=0:=(mul_eq_zero.mp hd).resolve_right
    (sub_ne_zero.mpr (hi.ne (by decide : (0:Three)≠1)))
  exact ⟨by simpa [hz] using h 0,hz⟩

theorem cubic_square (t:Three→ℂ) (hi:Function.Injective t)
    (a b c:ℂ) (h:∀ j,a+b*t j+c*(t j)^2=0) : c=0 := by
  have hd (i j:Three) (hij:i≠j) : b+c*(t i+t j)=0:=by
    apply (mul_eq_zero.mp (show (b+c*(t i+t j))*(t i-t j)=0 by
      linear_combination h i-h j)).resolve_right
    exact sub_ne_zero.mpr (hi.ne hij)
  have hc:c*(t 1-t 2)=0:=by
    linear_combination hd 0 1 (by decide)-hd 0 2 (by decide)
  exact (mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr (hi.ne (by decide : (1:Three)≠2)))

/-- Two high groups can share a single low group in the three-pole
branch. Their two residuals read the SAME two free coefficients. -/
theorem two_per_group (z:Bool→ℂ) (lam t:Three→ℂ)
    (hz:Function.Injective z) (hl:Function.Injective lam)
    (hne:∀ i j,z i≠lam j) (hi:Function.Injective t) :
    Function.Surjective (pairEval z lam t) := by
  let M:=pairEval z lam t
  have hm:Function.Injective M:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro v hv
    let a:=v (.inl false)
    let b:=v (.inl true)
    let c:=fun i => v (.inr (i,false))
    let d:=fun i => v (.inr (i,true))
    have he (i:Bool) (j:Three):
        c i+d i*t j+(a+b*t j)*(z i-lam j)⁻¹=0:=
      congrFun (LinearMap.mem_ker.mp hv) (i,j)
    have hh (y:Three→ℂ):∃ A B:ℂ,∀ j,(a+b*t j)*y j=A+B*t j:=by
      obtain ⟨w,hw⟩:=interpolation_surjective z lam hz hl hne (by decide) y
      refine ⟨a*w (.inl ())-w (.inr false)*c false-w (.inr true)*c true,
        b*w (.inl ())-w (.inr false)*d false-w (.inr true)*d true,?_⟩
      intro j
      have hu:w (.inl ())+∑ i:Bool,w (.inr i)*(z i-lam j)⁻¹=y j:=congrFun hw j
      rw [Fintype.sum_bool] at hu
      rw [← hu]
      linear_combination w (.inr false)*he false j+w (.inr true)*he true j
    obtain ⟨A,B,hB⟩:=hh t
    have hb:b=0:=cubic_square t hi (-A) (a-B) b (by
      intro j
      linear_combination hB j)
    obtain ⟨C,D,hD⟩:=hh (fun j => (t j)^2)
    have ha:a=0:=cubic_square t hi (-C) (-D) a (by
      intro j
      have hu:=hD j
      rw [hb,zero_mul,add_zero] at hu
      linear_combination hu)
    have hcd (i:Bool) : c i=0 ∧ d i=0:=affine_zero t hi (c i) (d i)
      (by intro j;simpa [ha,hb] using he i j)
    have hv0:v=0:=by
      funext x
      rcases x with i|⟨i,j⟩
      · cases i
        · exact ha
        · exact hb
      · cases j
        · exact (hcd i).1
        · exact (hcd i).2
    rw [hv0]
    exact Submodule.zero_mem _
  change Function.Surjective M
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hm,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card]
  decide

#print axioms one_per_group
#print axioms two_per_group
end
end ResearchVerification.Friedland.RectH2.CommonFloor
