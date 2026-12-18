import SplitAddressRead158
import EarlyPacketLadder97

/-! Exact selection coverage for the core earliest set and the
earlier-tail/leading-core complementary pivot. No rank is claimed
for the selected minor; this module only certifies its literal indices. -/
namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split153
noncomputable section

theorem earlier_core_pivot_covers {m k d p : ℕ}
    (hm : k+d=m) (hp : d≤p) (cat : Fin (p+1) ↪ Fin m)
    (order : Fin m → ℕ) (horder : StrictMono (fun j => order (cat j)))
    (v : Fin (p+1)) :
    ∃ E : Fin k ⊕ Fin d ≃ Fin m,
      (∀ t, outPart E t=cat (packetPick97 hp v t)) ∧
      ∀ t l, l≠v → order (cat l)≤order (outPart E t) → ∃ s, outPart E s=cat l := by
  obtain ⟨E,he⟩ := packet_pivot_equiv97 hm ((packetPick97 hp v).trans cat)
  have he' (t : Fin d) : outPart E t=cat (packetPick97 hp v t) := he t
  refine ⟨E,he',fun t l hne hle => ?_⟩
  rw [he'] at hle
  obtain ⟨u,hu⟩ := packetPick_earlier97 hp v t l hne (horder.le_iff_le.mp hle)
  exact ⟨u,(he' u).trans (congrArg cat hu)⟩

/-- All earlier tails at evaluation h, together with a leading subset
of the core, are exactly d distinct raw owner labels. In particular
every earlier-tail restriction is among the selected coordinates. -/
theorem tail_pivot_covers {m s d k q h : ℕ}
    (hm : s+d=m) (hq : k+q≤m) (hh : h≤q) (hh0 : 0<h)
    (hd : h-1≤d) (hk : d≤k) :
    ∃ E : Fin s ⊕ Fin d ≃ Fin m,
      (∀ l : Fin m, k≤l.val → l.val<k+h-1 → ∃ p, outPart E p=l) ∧
      (∀ l : Fin m, l.val<d-(h-1) → ∃ p, outPart E p=l) := by
  let e : Fin (h-1) ⊕ Fin (d-(h-1)) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  let S : Fin (h-1) ⊕ Fin (d-(h-1)) → Fin m :=
    Sum.elim (fun l => ⟨k+l.val,by have := l.isLt; omega⟩)
      (fun l => ⟨l.val,by have := l.isLt; omega⟩)
  have hinj : Function.Injective S := by
    intro x y he
    have hh := congrArg Fin.val he
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        apply congrArg Sum.inl
        apply Fin.ext
        change k+x.val=k+y.val at hh
        omega
      | inr y =>
        have hy := y.isLt
        change k+x.val=y.val at hh
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hx := x.isLt
        change x.val=k+y.val at hh
        omega
      | inr y =>
        apply congrArg Sum.inr
        apply Fin.ext
        exact hh
  let pick : Fin d ↪ Fin m := e.symm.toEmbedding.trans ⟨S,hinj⟩
  obtain ⟨E,he⟩ := packet_pivot_equiv97 hm pick
  refine ⟨E,?_,?_⟩
  · intro l hlo hhi
    let v : Fin (h-1) := ⟨l.val-k,by omega⟩
    refine ⟨e (.inl v),?_⟩
    rw [he]
    change S (e.symm (e (.inl v)))=l
    rw [e.symm_apply_apply]
    apply Fin.ext
    change k+(l.val-k)=l.val
    omega
  · intro l hl
    let v : Fin (d-(h-1)) := ⟨l.val,hl⟩
    refine ⟨e (.inr v),?_⟩
    rw [he]
    change S (e.symm (e (.inr v)))=l
    rw [e.symm_apply_apply]
    rfl

variable {a r : ℕ} {M : Fin a → ℕ}
variable (R : (Σ i,Fin (M i)) ≃ Fin r)
variable (w q : Fin a → ℕ) (paint : ∀ i,Fin (M i) → Fin a)

/-- Read the earlier-tail index back from the actual fixed address,
not merely from a separately generated seat list. -/
theorem literal_tail_index (i : Fin a) (v l : Fin (M i)) (n : ℕ) (V : Coords a)
    (hr : (withSplitAddress R w q paint).atTail (R ⟨i,v⟩) (R ⟨i,l⟩)=.tail n V) :
    w i≤l.val ∧ l.val<w i+q i ∧ n=l.val-w i+1 := by
  unfold SplitAddress.atTail at hr
  split at hr
  · contradiction
  rw [split_tail_at] at hr
  by_cases hl : w i≤l.val ∧ l.val<w i+q i
  · rw [if_pos hl] at hr
    exact ⟨hl.1,hl.2,(TailRole.tail.inj hr).1.symm⟩
  · rw [if_neg hl] at hr
    contradiction

/-- Exact earlier-coordinate cover in the form required by the literal
tail readback lemmas. A selected earlier pure row also uses this cover
by the implication n≤t<h. -/
theorem literal_tail_earlier_cover (i : Fin a) (v : Fin (M i)) {s d h : ℕ}
    (hm : s+d=M i) (hq : w i+q i≤M i) (hh : h≤q i) (hh0 : 0<h)
    (hd : h-1≤d) (hk : d≤w i) :
    ∃ E : Fin s ⊕ Fin d ≃ Fin (M i), ∀ l n V,
      (withSplitAddress R w q paint).atTail (R ⟨i,v⟩) (R ⟨i,l⟩)=.tail n V →
      n<h → ∃ p, outPart E p=l := by
  obtain ⟨E,hE,_⟩ := tail_pivot_covers hm hq hh hh0 hd hk
  refine ⟨E,fun l n V hr hn => ?_⟩
  obtain ⟨hlo,_,he⟩ := literal_tail_index R w q paint i v l n V hr
  exact hE l hlo (by omega)

#print axioms earlier_core_pivot_covers
#print axioms literal_tail_earlier_cover
end
end RectangularH3.SmallWide.Split158
