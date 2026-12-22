import EarlyPhysicalPacketPlanCore96
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

namespace RectangularH3.EarlyTransport46
open scoped BigOperators
noncomputable section

def packetIntervalEquiv105 {P I : Type} [Fintype P] [Fintype I]
    (sz : P → ℕ) (where_ : P → I) (start : P → ℕ) (cap : I → ℕ)
    (fit : ∀ p, start p + sz p ≤ cap (where_ p))
    (disj : ∀ p q, p ≠ q → where_ p = where_ q →
      start p+sz p≤start q ∨ start q+sz q≤start p)
    (hc : (∑ p, sz p) = ∑ i, cap i) :
    (Σ p, Fin (sz p)) ≃ (Σ i, Fin (cap i)) := by
  let f (u : Σ p, Fin (sz p)) : Σ i, Fin (cap i) :=
    ⟨where_ u.1,⟨start u.1+u.2.val,by
      have hu := u.2.isLt
      have hf := fit u.1
      omega⟩⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · rintro ⟨p,i⟩ ⟨q,j⟩ he
    have h1 : where_ p=where_ q := congrArg Sigma.fst he
    have h2 : start p+i.val=start q+j.val := congrArg (fun z => z.2.val) he
    by_cases hp : p=q
    · subst q
      exact congrArg (Sigma.mk p) (Fin.ext (Nat.add_left_cancel h2))
    · have hi := i.isLt
      have hj := j.isLt
      rcases disj p q hp h1 with hh|hh <;> omega
  · simpa only [Fintype.card_sigma,Fintype.card_fin] using hc

/-- Deterministic table addresses for all literal donor and receiver labels. -/
def physicalPlanOfTable105 {P I G : Type} [Fintype P] [Fintype I] [Fintype G]
    (S : I → ℕ) (Q : G → ℕ) (W : ℕ) (ok : I → G → Prop)
    (sz ss ts : P → ℕ) (s : P → I) (t : P → G)
    (sfit : ∀ p, ss p+sz p≤S (s p)) (tfit : ∀ p, ts p+sz p≤Q (t p))
    (sd : ∀ p q, p≠q → s p=s q → ss p+sz p≤ss q ∨ ss q+sz q≤ss p)
    (td : ∀ p q, p≠q → t p=t q → ts p+sz p≤ts q ∨ ts q+sz q≤ts p)
    (sc : (∑ p,sz p)=∑ i,S i) (tc : (∑ p,sz p)=∑ g,Q g)
    (hsize : ∀ p, sz p=0 ∨ W≤sz p ∧ sz p≤2*W-1)
    (hleg : ∀ p, ok (s p) (t p)) :
    PhysicalPacketPlan96 S Q W ok := by
  let e₁ := packetIntervalEquiv105 sz s ss S sfit sd sc
  let e₂ := packetIntervalEquiv105 sz t ts Q tfit td tc
  refine ⟨P,sz,t,s,ts,e₂,e₂.symm.trans e₁,hsize,fun _ _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro p i
    change (e₁ (e₂.symm (e₂ ⟨p,i⟩))).1 = _
    rw [e₂.symm_apply_apply]
    rfl
  · intro x
    obtain ⟨⟨p,i⟩,rfl⟩ := e₂.surjective x
    change ok (e₁ (e₂.symm (e₂ ⟨p,i⟩))).1 (e₂ ⟨p,i⟩).1
    rw [e₂.symm_apply_apply]
    exact hleg p

#print axioms packetIntervalEquiv105
#print axioms physicalPlanOfTable105
end
end RectangularH3.EarlyTransport46
