import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def targetPrefix96 {G : Type*} {V Qr Q : G → ℕ}
    (hQ : ∀ g, V g + Qr g = Q g) (x : Σ g, Fin (V g)) : Σ g, Fin (Q g) :=
  ⟨x.1, (finCongr (hQ x.1)) (Fin.castAdd (Qr x.1) x.2)⟩

def targetSuffix96 {G : Type*} {V Qr Q : G → ℕ}
    (hQ : ∀ g, V g + Qr g = Q g) (x : Σ g, Fin (Qr g)) : Σ g, Fin (Q g) :=
  ⟨x.1, (finCongr (hQ x.1)) (Fin.natAdd (V x.1) x.2)⟩

/-- The old reservation and the consecutive reservation differ by an
actual permutation of receiver labels. The residual suffix is fixed
pointwise, not merely carried to itself. -/
theorem paidTargetReorder96 {U G : Type*} [Fintype U] [Fintype G]
    (dst : U → G) (V Qr Q : G → ℕ)
    (s t : U ↪ (Σ g, Fin (V g)))
    (hs : ∀ u, (s u).1 = dst u) (ht : ∀ u, (t u).1 = dst u)
    (hc : Fintype.card U = ∑ g, V g)
    (hQ : ∀ g, V g + Qr g = Q g) :
    ∃ σ : Equiv.Perm (Σ g, Fin (Q g)),
      (∀ u, σ (targetPrefix96 hQ (s u)) = targetPrefix96 hQ (t u)) ∧
      (∀ u, σ (targetSuffix96 hQ u) = targetSuffix96 hQ u) ∧
      ∀ x, (σ x).1 = x.1 := by
  classical
  have hc' : Fintype.card U = Fintype.card (Σ g, Fin (V g)) := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hc
  let S : U ≃ (Σ g, Fin (V g)) :=
    Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨s.injective,hc'⟩)
  let T : U ≃ (Σ g, Fin (V g)) :=
    Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card t).mpr ⟨t.injective,hc'⟩)
  let P := S.symm.trans T
  let J : ((Σ g, Fin (V g)) ⊕ (Σ g, Fin (Qr g))) ≃ (Σ g, Fin (Q g)) :=
    (Equiv.sigmaSumDistrib (fun g => Fin (V g)) (fun g => Fin (Qr g))).symm.trans
      (Equiv.sigmaCongrRight (fun g => finSumFinEquiv.trans (finCongr (hQ g))))
  let σ := J.symm.trans ((Equiv.sumCongr P (Equiv.refl _)).trans J)
  have jL (x : Σ g, Fin (V g)) : J (.inl x) = targetPrefix96 hQ x := by
    rcases x with ⟨g,v⟩
    rfl
  have jR (x : Σ g, Fin (Qr g)) : J (.inr x) = targetSuffix96 hQ x := by
    rcases x with ⟨g,v⟩
    rfl
  have hleft (u : U) : σ (J (.inl (s u))) = J (.inl (t u)) := by
    change J ((Equiv.sumCongr P (Equiv.refl _)) (J.symm (J (.inl (S u))))) = J (.inl (T u))
    rw [J.symm_apply_apply]
    change J (.inl (T (S.symm (S u)))) = J (.inl (T u))
    rw [S.symm_apply_apply]
  have hright (u : Σ g, Fin (Qr g)) : σ (J (.inr u)) = J (.inr u) := by
    change J ((Equiv.sumCongr P (Equiv.refl _)) (J.symm (J (.inr u)))) = J (.inr u)
    rw [J.symm_apply_apply]
    rfl
  refine ⟨σ,fun u => ?_,fun u => ?_,fun x => ?_⟩
  · simpa only [jL] using hleft u
  · simpa only [jR] using hright u
  · obtain ⟨z,rfl⟩ := J.surjective x
    cases z with
    | inl a =>
      obtain ⟨u,hu⟩ := S.surjective a
      change s u = a at hu
      rw [←hu,hleft,jL,jL]
      exact (ht u).trans (hs u).symm
    | inr a => rw [hright]

#print axioms paidTargetReorder96
end RectangularH3.EarlyTransport46
