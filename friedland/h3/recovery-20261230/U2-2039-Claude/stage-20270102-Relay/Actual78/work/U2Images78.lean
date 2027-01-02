import U2Transport78
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 19000000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

variable {U:Fin a → Submodule ℂ (C b)} {k:ℕ}
namespace Assembly
variable (D:Assembly T a b z U) (u:Idx T a ↪ Fin n)
    (Y:Matrix (Fin n) (Fin b) ℂ) (j:Fin a) (Q:C b →ₗ[ℂ] C k)

abbrev atValue (x:ℂ) := projected Q (D.f j).φ (D.S j).s x
abbrev common := D.atValue j Q (D.S j).x
abbrev special := D.atValue j Q (D.S j).y

structure Images : Prop where
  source : ∀ w, w∈(D.f j).W ↔ weighted u Y j w ∈ blocks u Y (next59 j)
  physical : ∀ x w, D.atValue j Q x w=Q (weighted u Y j (diagonal (weight (D.S j).s x) w))
  short : ∀ (hp:p T z j.val ≤ T.M j.val) x w, w∈(D.f j).W →
    D.atValue j Q x w=∑ l:Fin (p T z j.val),
      (((D.S j).s (Fin.castLE hp l)-x)⁻¹ * w (Fin.castLE hp l)) •
        Q (Y (u ⟨j,Fin.castLE hp l⟩))
  full : finrank ℂ ↥((D.f j).W.map (D.common j Q))=T.d j.val
  inj : Function.Injective ((D.common j Q).domRestrict (D.f j).W)
  partialRank : finrank ℂ ↥((D.f j).W.map (D.special j Q))=T.d j.val-kept T z j.val
  starRank : CentralPlan.e T z j.val=1 →
    finrank ℂ ↥((D.f j).W.map (D.special j Q))=CentralPlan.r T z j.val
  starKer : ∀ w∈(D.f j).W, D.special j Q w=0 ↔ w∈(D.f j).E

theorem images (ker:LinearMap.ker Q=U (Compact.B j)) (hr:CentralPlan.r T z j.val<T.d j.val) :
    D.Images u (D.rebase u Y) j Q := by
  obtain ⟨_,dw,_,_,_,_,_,hx,hy⟩:=D.sizes j
  have dx:= (projected_rank ker (D.f j).φ (D.S j).s (D.S j).x (D.f j).W).trans hx
  have dy:= (projected_rank ker (D.f j).φ (D.S j).s (D.S j).y (D.f j).W).trans hy
  have eq (x:ℂ) (w:C (T.M j.val)) :
      D.atValue j Q x w=Q (weighted u (D.rebase u Y) j (diagonal (weight (D.S j).s x) w)) := by
    rw [D.weighted_eq]
    rfl
  refine ⟨D.exact_intersection _ _ j,eq,?_,dx,distinct_of_dim _ _ (dx.trans dw.symm),dy,?_,?_⟩
  · intro hp x w hw
    have s:=(D.f j).support _ hw
    rw [(D.sites j).1] at s
    exact (eq x w).trans (basic_sum _ _ _ hp _ s _ _ _)
  · intro st
    have ne:CentralPlan.r T z j.val≠0 := by
      intro e
      simp [CentralPlan.e,e] at st
    rw [show D.special j Q=projected Q (D.f j).φ (D.S j).s (D.S j).y from rfl,dy,
        kept,if_neg ne]
    omega
  intro w hw
  exact (kill_iff ker _).trans ((D.f j).kernel w hw)

theorem evaluate (η:ℂ) (ne:η≠0) (l:Fin (T.M j.val)) (w:C (T.M j.val)) (hw:w∈(D.f j).W) :
    let S := D.S j
    let value := η • eval54 (Q.comp (D.f j).φ) (S.vary 0) (speed S.p η) w l
    (l.val<S.p → value=0) ∧
    (S.star=true ∧ l.val=S.p → value= -D.special j Q w) ∧
    (S.p≤l.val → ¬(S.star=true ∧ l.val=S.p) → value= -D.common j Q w) := by
  dsimp only
  have sup:=(D.f j).support _ hw
  have e (h:(D.S j).p≤l.val) := move54 (Q.comp (D.f j).φ) (D.S j).s
    ((D.S j).vary 0) w l η sup h ne ((D.S j).base 0)
  refine ⟨fun h=>by rw [basic54 _ _ _ _ _ sup h,smul_zero],?_,?_⟩
  · intro mark
    rw [e (le_of_eq mark.2.symm),(D.S j).marked _ _ mark]
    rfl
  intro h out
  have val:(D.S j).vary 0 l=(D.S j).x := by
    simp only [Slope54.vary,if_neg (Nat.not_lt.mpr h),if_neg out,Pi.zero_apply,zero_mul,add_zero]
  rw [e h,val]
  rfl

#print axioms images
#print axioms evaluate
end Assembly
end
end RectangularH3.U2Jan.High77
