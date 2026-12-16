import SetPivot
import OverlapLift

/-! The disjoint two-row witness and the official paired-slot test use
the same forms and the same two linear relations. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {S T A B R J : Type*} [Fintype S] [Fintype T] [Fintype A] [Fintype B]

theorem gale_reindex (e : T ≃ S) {s : S → R} {W : J → S → ℂ}
    {x : R → A → ℂ} {y : R → B → ℂ} (h : GaleDirect s W x y) :
    GaleDirect (s ∘ e) (fun j t => W j (e t)) x y := by
  intro F hF hSum t
  let G : S → B → A → ℂ := F ∘ e.symm
  have hG (q : S) : Ann x y (s q) (G q) := by
    simpa only [G,Function.comp_apply,Equiv.apply_symm_apply] using hF (e.symm q)
  have hs (k : J) (j : B) (i : A) : ∑ q, W k q * G q j i = 0 := by
    rw [← e.sum_comp]
    simpa only [G,Function.comp_apply,Equiv.symm_apply_apply] using hSum k j i
  simpa only [G,Function.comp_apply,Equiv.symm_apply_apply] using h G hG hs (e t)

omit [Fintype S] [Fintype T] [Fintype A] [Fintype B] in
private def toPaired {m : ℕ} (e : S ≃ Unit ⊕ Fin (m-1)) : Double S → Paired m
  | .inl (i,t) => (e t).elim (fun _ => .inl i) (fun t => .inr (some (i,t)))
  | .inr _ => .inr none

omit [Fintype S] [Fintype T] [Fintype A] [Fintype B] in
private def fromPaired {m : ℕ} (e : S ≃ Unit ⊕ Fin (m-1)) : Paired m → Double S
  | .inl i => .inl (i,e.symm (.inl ()))
  | .inr (some (i,t)) => .inl (i,e.symm (.inr t))
  | .inr none => .inr ()

omit [Fintype S] [Fintype T] [Fintype A] [Fintype B] in
def pairedEquiv {m : ℕ} (e : S ≃ Unit ⊕ Fin (m-1)) : Double S ≃ Paired m where
  toFun := toPaired e
  invFun := fromPaired e
  left_inv := by
    rintro (⟨i,t⟩|⟨⟩)
    · have ht := e.symm_apply_apply t
      rcases he : e t with ⟨⟩|j
      · simp only [toPaired,he,Sum.elim_inl,fromPaired,Sum.inl.injEq,Prod.mk.injEq,true_and]
        simpa only [he] using ht
      · simp only [toPaired,he,Sum.elim_inr,fromPaired,Sum.inl.injEq,Prod.mk.injEq,true_and]
        simpa only [he] using ht
    · rfl
  right_inv := by
    rintro (i|_|⟨i,t⟩) <;> simp [toPaired,fromPaired]

omit [Fintype S] [Fintype T] [Fintype A] [Fintype B] in
theorem pairedEquiv_weight {m : ℕ} (e : S ≃ Unit ⊕ Fin (m-1)) (i : Fin 2) (t : Double S) :
    pairCharge m i (pairedEquiv e t) = doubleWeight i t := by
  rcases t with ⟨j,t⟩|⟨⟩
  · cases h : e t <;> simp [pairedEquiv,toPaired,pairCharge,doubleWeight,h]
  · rfl

theorem paired_from_double {m : ℕ} (hm : 0 < m) (hc : Fintype.card S = m)
    {s : Double S ↪ R} {x : R → A → ℂ} {y : R → B → ℂ}
    (h : GaleDirect s doubleWeight x y) (t : Paired m ↪ R) :
    ∃ X : R → A → ℂ, ∃ Y : R → B → ℂ, GaleDirect t (pairCharge m) X Y := by
  classical
  let e : S ≃ Unit ⊕ Fin (m-1) := Fintype.equivOfCardEq (by
    rw [hc,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    omega)
  let q := pairedEquiv e
  have hQ (r : Paired m) (i : Fin 2) : doubleWeight i (q.symm r) = pairCharge m i r := by
    have hq := pairedEquiv_weight e i (q.symm r)
    change pairCharge m i (q (q.symm r)) = _ at hq
    rwa [q.apply_symm_apply,eq_comm] at hq
  have h' : GaleDirect (s ∘ q.symm) (pairCharge m) x y := by
    simpa only [hQ] using gale_reindex q.symm h
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair t (s ∘ q.symm)
    t.injective (s.injective.comp q.symm.injective)
  have ht : π.symm ∘ (s ∘ q.symm) = t := by
    funext r
    exact (π.symm_apply_eq.mpr (hπ r).symm)
  have hh := gale_relabel (Equiv.refl A) (Equiv.refl B) π h'
  exact ⟨_,_,by simpa only [ht] using hh⟩

#print axioms paired_from_double
end
end RectangularH3.Gale
