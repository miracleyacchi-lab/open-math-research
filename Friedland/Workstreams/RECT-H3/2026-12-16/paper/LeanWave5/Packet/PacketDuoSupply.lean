import PacketDuoPicker

/-! # Full ordered two-receiver supply from a common packet layout -/
namespace RectangularH3.Packet.Duo

noncomputable section

variable {t u n d m a b c r : ℕ} {L : Layout a r} {g h : Fin a}

abbrev Block (t u n : ℕ) := Right t u ⊕ Fin n
abbrev Codes (t u n m : ℕ) := Block t u n ≃ Fin m

abbrev red (w : Codes t u n m) (i : Fin t) := w (.inl (.inl i))
abbrev blue (w : Codes t u n m) (i : Fin u) := w (.inl (.inr i))
abbrev plain (w : Codes t u n m) (i : Fin n) := w (.inr i)
abbrev first (w : Codes t u n m) (i : Right t u) := w (.inl i)

def centre : Block t u n → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)
def leading : Block t u n → Bool :=
  Sum.elim (Sum.elim (fun _ => true) (fun _ => false)) (fun _ => false)

def source (w : Codes t u n m) (j j' : Fin m → Fin r) : Index t u n → Fin r :=
  Sum.elim (Sum.elim (j ∘ blue w) (j ∘ plain w)) (j' ∘ first w)

structure Supply (L : Layout a r) (b c d : ℕ) (g h : Fin a)
    (w : Codes t u n m) (j : Fin m → Fin r) : Prop where
  lateRows : ∀ i l, ProductRow L b c g (j (blue w l)) (j (blue w i))
  monoRows : ∀ i, ∃ f : Fin (d+1) ↪ Fin n, ∀ k,
    ProductRow L b c g (j (plain w (f k))) (j (plain w i))
  earlyRows : ∀ i l, ProductRow L b c h (j (first w l)) (j (red w i))
  tailRows : ∀ i l, ProductRow L b c h (j (red w l)) (j (blue w i))

theorem supply (w : Codes t u n m) (j z : Fin m → Fin r) (hp : m ≤ b)
    (hj : Function.Injective (Sum.elim z j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (z l) = L.dest (j v))
    (hm : m = b-m+d) (hd : t+u=d+1) (hn : d<n)
    (hctr : ∀ x, L.center (j (w x)) = centre x)
    (hcol : ∀ x, L.color (j (w x)) = if leading x then h else g)
    (hlo : ∀ i l, L.level (j (red w i)) < L.level (j (blue w l))) :
    Supply L b c d g h w j := by
  let f : Right t u ↪ Fin m :=
    ⟨first w,fun _ _ he => Sum.inl.inj (w.injective he)⟩
  let f' : Fin n ↪ Fin m :=
    ⟨plain w,fun _ _ he => Sum.inr.inj (w.injective he)⟩
  have ha' (x : Right t u) : f x = first w x := rfl
  have hb' (x : Fin n) : f' x = plain w x := rfl
  have ha (v : Right t u) (l : Fin m) :
      (∃ x, f x = l) ↔ L.center (j l) = L.center (j (f v)) := by
    obtain ⟨x,rfl⟩ := w.surjective l
    rcases x with x|x
    · exact ⟨fun _ => by simp [ha',first,hctr,centre],fun _ => ⟨x,rfl⟩⟩
    simp [ha',first,hctr,centre]
  have hb (v : Fin n) (l : Fin m) :
      (∃ x, f' x = l) ↔ L.center (j l) = L.center (j (f' v)) := by
    obtain ⟨x,rfl⟩ := w.surjective l
    cases x <;> simp [hb',plain,hctr,centre]
  have hpairs := exact_pair (c:=c) j z hp hj ho hf hu hm f
    (by simp only [Right,Fintype.card_sum,Fintype.card_fin,hd]) ha
  refine ⟨?_,?_,?_,?_⟩
  · intro i l
    simpa only [ha',first,blue,win,hcol,leading,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,
      if_false,ite_self] using hpairs (.inr i) (.inr l)
  · exact mono_rows j z hp hj ho hf hu hm f' hn hb g (fun i => by simp [hb',plain,hcol,leading])
  · intro i l
    rcases l with l|l
    · simpa only [ha',first,red,win,hcol,leading,Sum.elim_inl,Sum.elim_inr,if_true,ite_self]
        using hpairs (.inl i) (.inl l)
    have hl := hpairs (.inl i) (.inr l)
    change ProductRow L b c (win L (j (red w i)) (j (blue w l))) _ _ at hl
    rw [win,if_pos (hlo i l)] at hl
    simpa [ha',first,red,hcol,leading] using hl
  intro i l
  have hl := hpairs (.inr i) (.inl l)
  change ProductRow L b c (win L (j (blue w i)) (j (red w l))) _ _ at hl
  rw [win,if_neg (not_lt_of_ge (hlo l i).le)] at hl
  simpa [ha',first,red,blue,hcol,leading] using hl

theorem combine {g' h' : Fin a} {w : Codes t u n m} {j j' : Fin m → Fin r}
    (hs : Supply L b c d g h w j) (hs' : Supply L b c d g' h' w j') (hh : h'=g) :
    Available L b c d g (source w j j') := by
  subst h'
  exact ⟨hs.lateRows,hs.monoRows,hs'.earlyRows,hs'.tailRows⟩

theorem source_inj {w : Codes t u n m} {j j' : Fin m → Fin r}
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (hne : ∀ x y, j x ≠ j' y) :
    Function.Injective (source w j j') := by
  have hf : Function.Injective (first w) := fun _ _ h => Sum.inl.inj (w.injective h)
  have hb : Function.Injective (blue w) := fun _ _ h => Sum.inr.inj (hf h)
  have hp : Function.Injective (plain w) := fun _ _ h => Sum.inr.inj (w.injective h)
  have hd (v : Fin u) (x : Fin n) : j (blue w v) ≠ j (plain w x) := by
    intro he
    cases w.injective (hj he)
  apply ((hj.comp hb).sumElim (hj.comp hp) hd).sumElim (hj'.comp hf)
  rintro (v|v) y <;> exact hne _ _

end
#print axioms supply
#print axioms combine
#print axioms source_inj
end RectangularH3.Packet.Duo
