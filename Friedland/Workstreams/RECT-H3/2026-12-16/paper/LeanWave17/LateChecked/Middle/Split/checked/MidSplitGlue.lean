import MidSplitReceiver
import MidMonoSupply
namespace RectangularH3.Packet.Split
open Mask Shift
noncomputable section
variable {a b c r : ℕ}

def five (g p j i v : Fin a) :=
  Apart g p j i ∧ v≠g ∧ v≠p ∧ v≠j ∧ v≠i

theorem independent {M A N : Fin a → ℕ}
    (label : ∀ i, Fin (M i) → Fin r)
    (act : ∀ i, Fin (A i) ↪ Fin (M i)) (aux : ∀ i, Fin (N i) ↪ Fin (M i))
    (hi : ∀ i, Function.Injective (label i))
    (hn : ∀ {i j}, i≠j → ∀ x y, label i x ≠ label j y)
    {g p j i v : Fin a} (h : five g p j i v) :
    Function.Injective (Sum.elim (label g) (Sum.elim (label p)
      (Sum.elim (Sum.elim (label j ∘ act j) (label i ∘ act i)) (label v ∘ aux v)))) := by
  obtain ⟨⟨hgp,hgj,hgi,hpj,hpi,hji⟩,hvg,hvp,hvj,hvi⟩ := h
  have hp := ((hi j).comp (act j).injective).sumElim
    ((hi i).comp (act i).injective) (fun x y => hn hji _ _)
  have hp' := hp.sumElim ((hi v).comp (aux v).injective) (by
    rintro (x|x) y
    · exact hn hvj.symm _ _
    exact hn hvi.symm _ _)
  apply (hi _).sumElim ((hi _).sumElim hp' ?_)
  · rintro x (y|(y|y)|y)
    · exact hn hgp _ _
    · exact hn hgj _ _
    · exact hn hgi _ _
    exact hn hvg.symm _ _
  rintro x ((y|y)|y)
  · exact hn hpj _ _
  · exact hn hpi _ _
  exact hn hvp.symm _ _

theorem permuted (M A N H T D : Fin a → ℕ) (σ μ τ ν : Equiv.Perm (Fin a))
    (hr : ∑ i, M i = r) (hc : 0<c) (hne : ∀ i, σ i ≠ i)
    (ha : ∀ i, five (τ i) (σ.symm (τ i)) (μ i) i (ν i))
    (hb : ∀ i, body b (M i) (M (σ i)) (A i) (H i) (T i) (D i) (N i) = true)
    (hw : ∀ i, window b c r (M (τ i)) (M (σ.symm (τ i)))
      (A (μ i)) (H (μ i)) (T (μ i)) (D (μ i))
      (A i) (H i) (T i) (D i) (N (ν i)) (D (ν i)) = true) :
    GridSpan a b c r := by
  classical
  simp only [body,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,beq_iff_eq,
    and_assoc] at hb
  let e : (Σ i, Fin (M i)) ≃ Fin r := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using hr)
  let W (i : Fin a) : Fin (A i) ⊕ Fin (N i) ≃ Fin (M i) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; exact (hb i).2.2.1)
  let act (i : Fin a) : Fin (A i) ↪ Fin (M i) :=
    ⟨W i ∘ Sum.inl,(W i).injective.comp Sum.inl_injective⟩
  let aux (i : Fin a) : Fin (N i) ↪ Fin (M i) :=
    ⟨W i ∘ Sum.inr,(W i).injective.comp Sum.inr_injective⟩
  let label : ∀ i, Fin (M i) → Fin r := fun i j => e ⟨i,j⟩
  let owner : Fin r → Fin a := fun j => (e.symm j).1
  let tag (j : Fin r) := (W (e.symm j).1).symm (e.symm j).2
  let idx (j : Fin r) := Sum.elim Fin.val Fin.val (tag j)
  let center : Fin r → ℂ := fun j => Sum.elim (fun _ => 0) (fun _ => 1) (tag j)
  let targets : Fin a → Bool → Fin a := fun i s => if s then τ i else τ (μ.symm i)
  let color (j : Fin r) : Fin a :=
    Sum.elim (fun _ => targets (owner j) (redAt (H (owner j)) (T (owner j)) (idx j)))
      (fun _ => τ (ν.symm (owner j))) (tag j)
  let level : Fin r → ℕ := fun j => j.val+r*idx j
  have hlevel : Function.Injective level := by
    intro i j he
    have hu := congrArg (fun x : ℕ => x%r) he
    simp only [level,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hu
    exact Fin.ext hu
  let P : Layout a r := ⟨owner,σ ∘ owner,color,center,level,hlevel⟩
  have ho (i : Fin a) (j : Fin (M i)) : owner (label i j)=i := by simp [owner,label]
  have hidx (i : Fin a) (v : Fin (A i)) : idx (label i (act i v))=v.val := by
    unfold idx tag label; rw [e.symm_apply_apply]; simp [act]
  have hca (i : Fin a) (v : Fin (A i)) : center (label i (act i v))=0 := by
    unfold center tag label; rw [e.symm_apply_apply]; simp [act]
  have hcn (i : Fin a) (v : Fin (N i)) : center (label i (aux i v))=1 := by
    unfold center tag label; rw [e.symm_apply_apply]; simp [aux]
  have hi (i : Fin a) : Function.Injective (label i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj (e.injective h)).2
  have hn {i l : Fin a} (h : i ≠ l) (x : Fin (M i)) (y : Fin (M l)) : label i x ≠ label l y :=
    fun he => h (Sigma.mk.inj (e.injective he)).1
  have hs (i : Fin a) : Supply P b c (H i) (T i) (D i) (targets i) (label i ∘ act i) := by
    obtain ⟨hp,hm,_,hd,ht,_⟩ := hb i
    refine Split.supply (label i) (label (σ i)) (act i) hp
      ((hi _).sumElim (hi _) (hn (hne i))) ?_ ?_ ?_ hm hd ht ?_ ?_
      (targets i) ?_
    · intros; simp only [P,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intro v l
      constructor
      · rintro ⟨x,rfl⟩; simp [P,hca]
      obtain ⟨x|x,rfl⟩ := (W i).surjective l
      · exact fun _ => ⟨x,rfl⟩
      change center (label i (aux i x)) = center (label i (act i v)) → _
      simp [hca,hcn]
    · intro j k hj
      have h' := Nat.mul_le_mul_left r (show j.val+1≤k.val from hj)
      rw [Nat.mul_succ] at h'
      have := (label i (act i j)).isLt
      simp only [P,level,Function.comp_apply,hidx]
      omega
    intro l
    change color (label i (act i l)) = _
    unfold color; rw [ho,hidx]; unfold tag label; rw [e.symm_apply_apply]; simp [act]
  have hm (i : Fin a) (v : Fin (N i)) :
      ∃ f : Fin (D i+1) ↪ Fin (N i), ∀ x, Duo.ProductRow P b c (τ (ν.symm i))
        (label i (aux i (f x))) (label i (aux i v)) := by
    obtain ⟨hp,hM,_,_,_,hn'⟩ := hb i
    have hd : D i<N i := by have := v.isLt; omega
    refine Mono.rows (label i) (label (σ i)) hp
      ((hi _).sumElim (hi _) (hn (hne i))) ?_ ?_ ?_ hM (aux i) (aux i).injective hd ?_ _ ?_ v
    · intros; simp only [P,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intro w l
      constructor
      · rintro ⟨x,rfl⟩; simp [P,hcn]
      obtain ⟨x|x,rfl⟩ := (W i).surjective l
      · change center (label i (act i x)) = center (label i (aux i w)) → _
        simp [hca,hcn]
      exact fun _ => ⟨x,rfl⟩
    intro l
    change color (label i (aux i l)) = _
    unfold color; rw [ho]; unfold tag label; rw [e.symm_apply_apply]; simp [aux]
  have hall (g : Fin a) : Nonempty (Placement P b c g) := by
    obtain ⟨i,rfl⟩ := τ.surjective g
    obtain ⟨_,_,_,hd,ht,_⟩ := hb i
    obtain ⟨_,_,_,hd',ht',_⟩ := hb (μ i)
    refine receive_split (independent label act aux hi hn (ha i)) (ho _) ?_ ?_
      (hs (μ i)) (hs i) ?_ rfl ?_ ht' (ht'.trans hd'.le) (ht.trans hd.le) hc (hw i)
    · intros; simp only [P,ho]
    · intros; simp only [P,Function.comp_apply,ho,σ.apply_symm_apply]
    · simp [targets]
    intro v
    have hx := hm (ν i) v
    rw [ν.symm_apply_apply] at hx
    exact hx
  exact grid_of_placements P (fun g => Classical.choice (hall g))

end
#print axioms permuted
end RectangularH3.Packet.Split
