import OrbitAnchor28
import Mathlib.Data.Fin.Rev

/-! Symmetry of genuine anchored character blocks. The free labels do not
move; anchor labels reverse simultaneously on all three axes. -/
namespace RectangularH3.OrbitFixed28.Anchor.Rev32

variable {a b c s f n : ℕ} [NeZero n]
variable {A : Fin a → Fin n} {B : Fin b → Fin n} {C : Fin c → Fin n}
variable {α : Fin f → Fin a} {β : Fin f → Fin b} {γ : Fin f → Fin c}
variable {p q r h k : Fin n}
variable {F : Type*} [CommSemiring F]

def labels (s f : ℕ) : Equiv.Perm (Fin (s+f)) :=
  (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin s)) (Fin.revPerm (n:=f)))).trans finSumFinEquiv

theorem flip_fixed (ha : ∀ t, α t.rev = (α t).rev)
    (x : Fin s → Fin a → F) (t : Fin (s+f)) (i : Fin a) :
    fixed α (fun d l => x d l.rev) t i = fixed α x (labels s f t) i.rev := by
  unfold fixed
  have eq : finSumFinEquiv.symm (labels s f t) =
      Equiv.sumCongr (Equiv.refl (Fin s)) (Fin.revPerm (n:=f)) (finSumFinEquiv.symm t) := by
    simp only [labels,Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [eq]
  cases (finSumFinEquiv.symm t : Fin s ⊕ Fin f) with
  | inl d => rfl
  | inr e =>
    change (if α e = i then (1 : F) else 0) = if α e.rev = i.rev then 1 else 0
    simp only [ha, Fin.rev_injective.eq_iff]

theorem reverse_weight (hA : ∀ i, A i.rev + A i = p)
    (hB : ∀ j, B j.rev + B j = q) (hC : ∀ l, C l.rev + C l = r)
    (hk : k+h = p+(q+r)) (i : Fin a) (j : Fin b) (l : Fin c)
    (hw : A i + (B j + C l) = h) : A i.rev + (B j.rev + C l.rev) = k := by
  suffices A i.rev + (B j.rev + C l.rev) + h = k+h from add_right_cancel this
  rw [hk,← hw,← hA i,← hB j,← hC l]
  ac_rfl

def flipVelocity (q : ArmIndex a b c (s+f) → F) : ArmIndex a b c (s+f) → F :=
  fun (t,d) => match d with
  | .inl i => q (labels s f t,.inl i.rev)
  | .inr (.inl j) => q (labels s f t,.inr (.inl j.rev))
  | .inr (.inr l) => q (labels s f t,.inr (.inr l.rev))

theorem reversed (hA : ∀ i, A i.rev + A i = p)
    (hB : ∀ j, B j.rev + B j = q) (hC : ∀ l, C l.rev + C l = r)
    (ha : ∀ t, α t.rev = (α t).rev)
    (hb : ∀ t, β t.rev = (β t).rev)
    (hc : ∀ t, γ t.rev = (γ t).rev)
    (hk : k+h = p+(q+r))
    (ok : Good A B C α β γ s k F) : Good A B C α β γ s h F := by
  obtain ⟨x,y,z,surj⟩ := ok
  refine ⟨(fun t i => x t i.rev),(fun t j => y t j.rev),(fun t l => z t l.rev),?_⟩
  intro T
  let fwd : Bucket A B C h → Bucket A B C k := fun d =>
    ⟨(d.val.1.rev,d.val.2.1.rev,d.val.2.2.rev),
      reverse_weight hA hB hC hk _ _ _ d.property⟩
  let bwd : Bucket A B C k → Bucket A B C h := fun d =>
    ⟨(d.val.1.rev,d.val.2.1.rev,d.val.2.2.rev),
      reverse_weight hA hB hC ((add_comm h k).trans hk) _ _ _ d.property⟩
  obtain ⟨v,hv⟩ := surj (T ∘ bwd)
  refine ⟨flipVelocity (s:=s) (f:=f) v,?_⟩
  funext d
  have hT : bwd (fwd d) = d := by
    apply Subtype.ext
    simp [bwd, fwd]
  have he := congrFun hv (fwd d)
  rw [Function.comp_apply,hT] at he
  change (tangentMatrix (fixed α x) (fixed β y) (fixed γ z)).mulVec v
    (d.val.1.rev,d.val.2.1.rev,d.val.2.2.rev) = T d at he
  change (tangentMatrix (fixed α (fun t i => x t i.rev))
    (fixed β (fun t j => y t j.rev)) (fixed γ (fun t l => z t l.rev))).mulVec
    (flipVelocity (s:=s) (f:=f) v) (d.val.1,d.val.2.1,d.val.2.2) = T d
  rw [← he,tangentMatrix_action,tangentMatrix_action]
  symm
  rw [← Equiv.sum_comp (labels s f)]
  apply Finset.sum_congr rfl
  intro t _
  simp only [flip_fixed ha,flip_fixed hb,flip_fixed hc,flipVelocity]

#print axioms reversed
end RectangularH3.OrbitFixed28.Anchor.Rev32
