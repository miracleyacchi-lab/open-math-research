import PacketShiftPrefix

/-! # Shifted packets: all four row lists with unequal donor sizes -/
namespace RectangularH3.Packet.Shift
open Duo

noncomputable section

variable {t u n d m p a b c r : ℕ} {L : Layout a r} {g h : Fin a}

structure Feed (L : Layout a r) (b c d : ℕ) (g h : Fin a)
    (w : Codes t u n m) (j : Fin m → Fin r) : Prop where
  lateRows : ∀ i, ∃ f : Fin (d-t+1) ↪ Fin u, ∀ k,
    ProductRow L b c g (j (blue w (f k))) (j (blue w i))
  monoRows : ∀ i, ∃ f : Fin (d+1) ↪ Fin n, ∀ k,
    ProductRow L b c g (j (plain w (f k))) (j (plain w i))
  earlyRows : ∀ i, ∃ f : Fin (d+1) ↪ Right t u, ∀ k,
    ProductRow L b c h (j (first w (f k))) (j (red w i))
  tailRows : ∀ i l, ProductRow L b c h (j (red w l)) (j (blue w i))

theorem feed (w : Codes t u n m) (j : Fin m → Fin r) (z : Fin p → Fin r)
    (hp : p ≤ b) (hj : Function.Injective (Sum.elim z j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (z l) = L.dest (j v))
    (hm : m = b-p+d) (hd : d<t+u) (ht : t≤d) (hn : n=0 ∨ d<n)
    (hctr : ∀ x, L.center (j (w x)) = centre x)
    (hcol : ∀ x, L.color (j (w x)) = if leading x then h else g)
    (hlo : ∀ i l, L.level (j (red w i)) < L.level (j (blue w l))) :
    Feed L b c d g h w j := by
  have hr := prefix_rows (c:=c) w j z hp hj ho hf hu hm hd hctr
  have hl (i : Fin u) : (∃ f : Fin (d-t+1) ↪ Fin u, ∀ k,
      ProductRow L b c g (j (blue w (f k))) (j (blue w i))) ∧
      ∀ l, ProductRow L b c h (j (red w l)) (j (blue w i)) := by
    obtain ⟨S,hc,hv,ho',hR⟩ := hr (.inr i)
    have he : ∀ l : Fin t, Sum.inl l ∈ S := early_subset hc ht
      (fun x hx l => ho' _ hx _ (by simp) (hlo l x).le)
    constructor
    · obtain ⟨f,hf'⟩ := late_select i hc hv he
      refine ⟨f,fun k => ?_⟩
      rcases hf' k with hfi|hfi
      · rw [hfi]; exact Allowed.ordinary _ _
      simpa [win,first,blue,hcol,leading] using hR _ hfi
    intro l
    have hw := hR _ (he l)
    change ProductRow L b c (win L (j (blue w i)) (j (red w l))) _ _ at hw
    rw [win,if_neg (not_lt_of_ge (hlo l i).le)] at hw
    simpa [first,red,blue,hcol,leading] using hw
  refine ⟨fun i => (hl i).1,?_,?_,fun i => (hl i).2⟩
  · intro i
    let T := Finset.univ.image (plain w)
    have hi : Function.Injective (plain w) := fun _ _ h => Sum.inr.inj (w.injective h)
    have hT (x : Fin m) : x ∈ T ↔ ∃ y, plain w y = x := by simp [T]
    have htn : d < T.card := by
      rw [show T = _ from rfl,Finset.card_image_of_injective _ hi,Finset.card_univ,
        Fintype.card_fin]
      have hi' := i.isLt
      omega
    have hg (l : Fin m) (hmem : l ∈ T) : L.color (j l) = g := by
      obtain ⟨x,rfl⟩ := (hT _).mp hmem
      simp [plain,hcol,leading]
    have he (l : Fin m) : l ∈ T ↔ L.center (j l) = L.center (j (plain w i)) := by
      obtain ⟨x,rfl⟩ := w.surjective l
      cases x <;> simp [hT,plain,hctr,centre]
    obtain ⟨f,hf'⟩ := group_rows (c:=c) L g j z hp hj (plain w i) (ho _) (hf _) (hu _)
      hm T htn he hg
    choose q hq using fun k => (hT _).mp (hf' k).1
    have hq' : Function.Injective q := by
      intro x y h'
      exact f.injective ((hq x).symm.trans ((congrArg _ h').trans (hq y)))
    refine ⟨⟨q,hq'⟩,fun k => ?_⟩
    change ProductRow L b c g (j (plain w (q k))) _
    rw [hq]
    exact (hf' k).2
  intro i
  obtain ⟨S,hc,hv,_,hR⟩ := hr (.inl i)
  let T := insert (.inl i) S
  have hT : T.card = d+1 := by unfold T; rw [Finset.card_insert_of_notMem hv,hc]
  let e : Fin (d+1) ≃ (↥T) := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe,hT])).symm
  have hrow (x : Right t u) (hx : x ∈ T) :
      ProductRow L b c h (j (first w x)) (j (red w i)) := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Allowed.ordinary _ _
    rcases x with l|l
    · simpa [win,first,red,hcol,leading] using hR _ hx
    have hw := hR _ hx
    change ProductRow L b c (win L (j (red w i)) (j (blue w l))) _ _ at hw
    rw [win,if_pos (hlo i l)] at hw
    simpa [first,red,hcol,leading] using hw
  exact ⟨⟨fun k => (e k).val,fun _ _ h' => e.injective (Subtype.ext h')⟩,
    fun k => hrow _ (e k).property⟩

end
#print axioms feed
end RectangularH3.Packet.Shift
