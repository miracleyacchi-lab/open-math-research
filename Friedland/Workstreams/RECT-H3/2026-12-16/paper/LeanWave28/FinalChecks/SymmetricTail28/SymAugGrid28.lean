import SymGrid28
import SymAugOpen28
import SymAugZero28

namespace RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
variable {m n b : ℕ} {P R T : Type*}
    [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T]

theorem framed_aug (hm : 0<m) (hb : Fintype.card P=b)
    (E : Labels P m ≃ Bucket m ⊕ T) (tag : Labels P m → Bucket m)
    (hE : ∀ k, tag (E.symm (.inl k))=k)
    (g : P → Fin m) (s : Option P → ℂ) (hs : Function.Injective s)
    (rec : Bucket m → R → P) (hr : ∀ k i, tag (.inl (rec k i))=k)
    (aM : Bucket m → Mark m P) (hM : ∀ k, tag (pick (aM k).1 (aM k).2)=k)
    (v w : SharedVar P → ℂ)
    (hv : Submodule.span ℂ (Set.range (sharedRel v))=⊤)
    (hw : Submodule.span ℂ (Set.range (sharedRel w))=⊤)
    (h₀ : ∀ k, Aug g (rec k) (aM k) s s v w) (h₁ : ∀ k, Aug g (rec k) (aM k) s s w v) :
    GridSpan 4 b (b+2*m+2) (2*b+2*m) := by
  have hc : Fintype.card (ThirdSpace m T)=b+2*m+2 := by
    have h := Fintype.card_congr E
    simp only [ThirdSpace,Labels,Bucket,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hb] at h ⊢
    omega
  let a : Fin 4 → A4 := pAxis
  have hm' (u t : Fin 2) (k : Bucket m) (i : R) :
      frame E tag u (.inl (rec k i))-slot u k ∈ Submodule.span ℂ (Set.range (frame E tag t)) := by
    simpa only [hr] using frame_mark E tag hE u t (.inl (rec k i))
  have hmM (u t : Fin 2) (k : Bucket m) :
      frame E tag u (pick (aM k).1 (aM k).2)-slot u k ∈ Submodule.span ℂ (Set.range (frame E tag t)) := by
    simpa only [hM] using frame_mark E tag hE u t (pick (aM k).1 (aM k).2)
  refine split_grid hb hc (by omega : b+m+(b+m)=2*b+2*m)
    (a 0) (a 1) (a 2) (a 3) g s hs v w (frame E tag 0) (frame E tag 1) ?_
  intro F hZ hW hD hB
  have u := gone_aug hm F g s hs v w hw _ _ _ rec (hm' 0 1) aM (hmM 0 1)
    (frame_top E tag hE 0 1 (by decide)) h₀ hZ hW hD
  have t := gone_aug hm F g s hs w v hv _ _ _ rec (hm' 1 0) aM (hmM 1 0)
    (frame_top E tag hE 1 0 (by decide)) h₁ hW hZ hB
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  apply LinearMap.ext; intro z
  change F x y z=0
  have hp (i : Fin 4) : F (pAxis i) y z=0 := by
    fin_cases i
    · exact (t y z).1
    · exact (t y z).2
    · exact (u y z).1
    · exact (u y z).2
  rw [p_expand x]
  simp [LinearMap.sum_apply,LinearMap.smul_apply,hp]

variable [NeZero m]

def tailTag : Labels (Tail m n) m → Bucket m :=
  Sum.elim (Sum.elim Prod.fst (fun t => t.elim (.inl 0) Sum.inr)) (fun _ => .inl 1)

theorem tail_mark (k : Bucket m) :
    tailTag (n:=n) (pick (addMark (n:=n) k).1 (addMark k).2)=k := by
  cases k with
  | inl i => fin_cases i <;> rfl
  | inr _ => rfl

theorem tail_grid (hw : m≤2*n) :
    let b := (m+2)*n+(m+1)
    GridSpan 4 b (b+2*m+2) (2*b+2*m) := by
  classical
  let i₀ : Fin n := ⟨0,by have := NeZero.pos m;omega⟩
  let head : Bucket m → Labels (Tail m n) m := fun k => .inl (recv k i₀)
  have hi : Function.Injective head :=
    fun _ _ he => congrArg Prod.fst (Sum.inl.inj (Sum.inl.inj he))
  let _ : Fintype (dropHead head) := Fintype.ofFinite _
  let E := splitHead head hi
  have hE (k) : tailTag (E.symm (.inl k))=k := by
    rw [show E=splitHead head hi from rfl,split_head]
    rfl
  let se := Fintype.equivFin (Option (Tail m n))
  let s (j : Option (Tail m n)) : ℂ := (se j).val
  have hs : Function.Injective s := fun _ _ e => se.injective (Fin.ext (Nat.cast_injective e))
  obtain ⟨v,w,hv,hw',h₀,h₁⟩ := aug_slices hw s hs
  have hb : Fintype.card (Tail m n)=(m+2)*n+(m+1) := by
    simp only [Tail,Pad,Lot,Bucket,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_option,add_comm 2 m]
  exact framed_aug (NeZero.pos m) hb E tailTag hE hue s hs recv
    (fun _ _ => rfl) addMark tail_mark v w hv hw' h₀ h₁

omit [NeZero m] in
theorem even_full (b m : ℕ) (hp : 0<m) (hb : 4≤b)
    (hc : (2*m)*(2*m+4)<2*b+2*m+4) :
    GridSpan 4 b (b+2*m+2) (expected 4 b (b+2*m+2)) := by
  by_cases hr : b%(m+2)≤m
  · exact even_rank b m hp hb hr hc
  let _ : NeZero m := ⟨hp.ne'⟩
  let n := b/(m+2)
  have he : b=(m+2)*n+(m+1) := by
    have h : b%(m+2)=m+1 := by have := Nat.mod_lt b (show 0<m+2 by omega);omega
    rw [←h,add_comm]
    exact (Nat.mod_add_div b (m+2)).symm
  have hw : m≤2*n := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (m+2) (show 2*n+1≤m by omega)]
  rw [(long_rank_iff b (2*m) hb).mpr hc,he]
  exact tail_grid hw

#print axioms framed_aug
#print axioms tail_grid
#print axioms even_full
end
end RectangularH3.OneSided.Many.Symmetric
