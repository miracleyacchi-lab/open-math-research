import PacketResidues
import PacketGroups
import PacketDivisible

/-!
# Layered primary packets, including when the donor exceeds the number of slots

The integer parameter q is the number of residue packets. The hypothesis
requiring the entire donor to fit in e slots is replaced by m ≤ e*q.
The rows occupying the same slot are supported in genuinely different
packets, not merely counted as different.
-/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r m p s q : ℕ}

def LayerCut (b c r s p m q : ℕ) : Prop :=
  b ≤ s+p ∧ p < b ∧ b ≤ m+p ∧ s ≤ b ∧ s+p ≤ c ∧ s+p ≤ r ∧
  0 < q ∧ m ≤ (c-s-p)*q ∧ q*(m+p-b+1) ≤ b-s ∧ q*(m+p-b+1) ≤ m ∧
  (b-s)*(c-s-p) ≤ r-s-p + m*(m+p-b)

instance (b c r s p m q : ℕ) : Decidable (LayerCut b c r s p m q) := by
  unfold LayerCut
  infer_instance

theorem layered_receiver (L : Layout a r) (g : Fin a)
    (o : Fin s → Fin r) (u : Fin p → Fin r) (j : Fin m → Fin r)
    (hinj : Function.Injective (Sum.elim o (Sum.elim u j)))
    (ho : ∀ i, L.owner (o i) = g)
    (hp : ∀ l v, L.owner (u l) = L.owner (u v))
    (hpf : ∀ l, L.dest (u l) = g)
    (hj : ∀ v l, L.owner (j l) = L.owner (j v))
    (hjf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (u l) = L.dest (j v))
    (hc : ∀ l, L.color (j l) = g)
    (hd : ∀ l, L.center (j l) = (l.val % q : ℕ))
    (hpos : 0 < c) (h : LayerCut b c r s p m q) :
    Nonempty (Placement L b c g) := by
  obtain ⟨hw,hp',hm,hs,he,hr,hq,hl,hcap,hm',hroom⟩ := h
  have hprev (v l : Fin p) : Allowed L b c g (.inl (u l),.inl (u v)) := by
    have h := Allowed.full (L:=L) (b:=b) (c:=c) (u v) (u l) (hp l v)
      ((hpf l).trans (hpf v).symm)
    rw [hpf] at h
    exact h
  have hrgn (v l : Fin m) : l ∈ region q v ↔ L.center (j l) = L.center (j v) := by
    rw [hd,hd]
    simp [region]
  have hsel (v : Fin m) := group_rows (c:=c) L g j u hp'.le
    (Sum.elim_injective.mp hinj).2.1 v (hj v) (hjf v) (hu v)
    (show m = b-p+(m+p-b) by omega) (region q v) (region_size hq hm' v)
    (hrgn v) (fun l _ => hc l)
  choose pick hpk using hsel
  refine overlay L g o u j hinj ho hprev (fun _ => m+p-b) (slotOf hq hl) pick ?_
    (fun v i => (hpk v i).2) (residue_load hq hl hcap) hpos hw (by omega)
    (by omega) hr ?_
  · intro v w heq i i' hii
    have hv := (Finset.mem_filter.mp (hpk v i).1).2
    have hw' := (Finset.mem_filter.mp (hpk w i').1).2
    rw [hii] at hv
    exact same_slot hq hl v w heq (hv.symm.trans hw')
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hroom

theorem layered_primary (M Q : Fin a → ℕ) (ha : 3 ≤ a) (hr : ∑ i, M i = r)
    (hc : 0 < c)
    (h : ∀ i, LayerCut b c r
      (M (finRotate a (finRotate a i))) (M (finRotate a i)) (M i) (Q i)) :
    GridSpan a b c r := by
  classical
  let σ := finRotate a
  let e : (Σ i, Fin (M i)) ≃ Fin r := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hr)
  let label : ∀ i, Fin (M i) → Fin r := fun i j => e ⟨i,j⟩
  let owner : Fin r → Fin a := fun j => (e.symm j).1
  let center : Fin r → ℂ := fun j => ((e.symm j).2.val % Q (owner j) : ℕ)
  have ho (i : Fin a) (j : Fin (M i)) : owner (label i j) = i := by
    unfold owner label
    rw [e.symm_apply_apply]
  have hd (i : Fin a) (j : Fin (M i)) : center (label i j) = (j.val % Q i : ℕ) := by
    unfold center
    rw [ho]
    unfold label
    rw [e.symm_apply_apply]
  have hi (i : Fin a) : Function.Injective (label i) := by
    intro l j hlj
    have he : (Sigma.mk i l : Σ i, Fin (M i)) = ⟨i,j⟩ := e.injective hlj
    exact eq_of_heq (Sigma.mk.inj he).2
  have hdis {i j : Fin a} (hne : i ≠ j) (u : Fin (M i)) (v : Fin (M j)) :
      label i u ≠ label j v := by
    intro he
    exact hne ((ho i u).symm.trans ((congrArg owner he).trans (ho j v)))
  let L : Layout a r := ⟨owner,σ ∘ owner,σ ∘ σ ∘ owner,center,Fin.val,Fin.val_injective⟩
  have hall (g : Fin a) : Nonempty (Placement L b c g) := by
    obtain ⟨k,rfl⟩ := σ.surjective g
    obtain ⟨i,rfl⟩ := σ.surjective k
    have hinj : Function.Injective
        (Sum.elim (label (σ (σ i))) (Sum.elim (label (σ i)) (label i))) := by
      apply (hi _).sumElim ((hi _).sumElim (hi _) (hdis (rotate_ne ha i).1))
      rintro u (v|v)
      · exact hdis (rotate_ne ha (σ i)).1 u v
      exact hdis (rotate_ne ha i).2 u v
    refine layered_receiver L (σ (σ i)) (label _) (label _) (label _) hinj
      (ho _) ?_ ?_ ?_ ?_ ?_ ?_ (hd i) hc (h i)
    all_goals intros; simp only [L,Function.comp_apply,ho]
  exact grid_of_placements L (fun g => Classical.choice (hall g))

end

#print axioms layered_receiver
#print axioms layered_primary

end RectangularH3.Packet
