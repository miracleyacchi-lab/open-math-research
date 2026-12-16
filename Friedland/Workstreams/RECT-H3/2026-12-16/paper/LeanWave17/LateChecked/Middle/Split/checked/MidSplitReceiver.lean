import MidSplitSlots
import MidSplitSupply
import MidSplitTest
import MidMaskLimit
namespace RectangularH3.Packet.Split
open Mask Duo
noncomputable section
variable {a b c r e k m h t d m' h' t' d' n y s p : ℕ}
  {g : Fin a} {j : Fin m → Fin r} {j' : Fin m' → Fin r}
  {w : Fin n → Fin r} {L : Layout a r} {G G' : Bool → Fin a}

theorem capacity_ok (hw : capacity e k m h t d m' h' t' d' n y = true) :
    n≤e ∧ (n=0 ∨ y+1≤k) ∧
    ∃ E K, E≤e ∧ K≤k ∧ (E+n≤e ∨ K+(y+1)≤k) ∧
      m≤E ∧ m'≤E ∧ limits m h t d m' h' t' d' E K = true := by
  simp only [capacity,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,beq_iff_eq,and_assoc] at hw
  obtain ⟨hn,hy,hw⟩ := hw
  refine ⟨hn,hy,?_⟩
  rcases hw with h|⟨hl,hr,hk,hb⟩
  · exact ⟨e-n,k,by omega,le_rfl,Or.inl (by omega),h⟩
  exact ⟨e,k-(y+1),le_rfl,by omega,Or.inr (by omega),hl,hr,hb⟩

theorem receive_split {o : Fin s → Fin r} {z : Fin p → Fin r}
    (hinj : Function.Injective (Sum.elim o (Sum.elim z (Sum.elim (Sum.elim j j') w))))
    (ho : ∀ i, L.owner (o i)=g) (hz : ∀ i l, L.owner (z l)=L.owner (z i))
    (hf : ∀ i, L.dest (z i)=g)
    (hs : Supply L b c h t d G j) (hs' : Supply L b c h' t' d' G' j')
    (hg : G false=g) (hg' : G' true=g)
    (hm : ∀ v, ∃ f : Fin (y+1) ↪ Fin n, ∀ i, ProductRow L b c g (w (f i)) (w v))
    (hd : h+t≤d) (ht : h+t≤m) (ht' : h'+t'≤m')
    (hpos : 0<c) (hw : window b c r s p m h t d m' h' t' d' n y = true) :
    Nonempty (Placement L b c g) := by
  simp only [window,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hw
  obtain ⟨ha,hb,hc,hr,hk,hroom⟩ := hw
  obtain ⟨hn,hy,E,K,he,hu,hpair,hl,hr',hlim⟩ := capacity_ok hk
  have hh : h'≤m' := by omega
  choose f hf' using Mask.pick hs hs' hg hg'
  choose fm hfm using hm
  let W : Both m m' → ℕ := wt h t d h' t' d'
  let P : Both m m' → Fin E := loc ht hl hh hr'
  let F : ∀ v : Both m m' ⊕ Fin n, Fin (weights W y v+1) ↪ Both m m' ⊕ Fin n
    | .inl v => ⟨Sum.inl ∘ f v, Sum.inl_injective.comp (f v).injective⟩
    | .inr v => ⟨Sum.inr ∘ fm v, Sum.inr_injective.comp (fm v).injective⟩
  have hprev (v l : Fin p) : Allowed L b c g (.inl (z l),.inl (z v)) := by
    have hx := Allowed.full (L:=L) (b:=b) (c:=c) (z v) (z l) (hz v l)
      ((hf l).trans (hf v).symm)
    rw [hf] at hx
    exact hx
  have hcap : ∀ z, load P W z ≤ K := load_bound hd ht hl ht' hh hr' (check_limits hlim)
  refine overlay L g o z (Sum.elim (Sum.elim j j') w) hinj ho hprev (weights W y)
    (join P he hn) F ?_ ?_ (join_load P W he hn hcap hu hy hpair)
    hpos ha (by omega) (by omega) hr ?_
  · rintro (v|v) (u|u) hv i i' hEq
    · have hin := Sum.inl.inj hEq
      have hv' := congrArg Fin.val hv
      have hx : P v = P u := Fin.ext hv'
      exact congrArg Sum.inl (distinct ht hl hh hr' hx
        ((hf' v i).1.symm.trans ((congrArg Mask.side hin).trans (hf' u i').1)))
    · cases hEq
    · cases hEq
    have hv' := congrArg Fin.val hv
    change c-s-p-1-v.val=c-s-p-1-u.val at hv'
    exact congrArg Sum.inr (Fin.ext (by omega))
  · rintro (v|v) i
    · exact (hf' v i).2
    exact hfm v i
  simp only [W,Fintype.sum_sum_type,weights,wt,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [sum_red ht']
  have := sum_blue ht hd
  simp only [bill] at hroom
  simp only [charge] at *
  omega

end
#print axioms receive_split
end RectangularH3.Packet.Split
