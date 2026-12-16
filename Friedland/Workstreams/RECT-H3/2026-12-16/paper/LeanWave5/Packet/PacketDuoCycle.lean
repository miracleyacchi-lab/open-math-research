import PacketDuoReceiver
import PacketDuoSupply
import PacketPrimary

/-!
# A single genuine configuration for a four-term cyclic routing

The ordinary labels at a receiver i+3, its predecessor i+2, the late and
monochrome packet of i+1, and the first centre of i are disjoint. The
same labelling, color and global order are used for every receiver.
-/
namespace RectangularH3.Packet.Duo

noncomputable section

variable {t u n d m a b c r : ℕ}

theorem third_ne (ha : 4 ≤ a) (i : Fin a) :
    finRotate a (finRotate a (finRotate a i)) ≠ i := by
  cases a with
  | zero => omega
  | succ n =>
    have hv (j : Fin (n+1)) : (finRotate (n+1) j).val =
        if j.val = n then 0 else j.val + 1 := by
      rw [coe_finRotate]
      simp [Fin.ext_iff]
    have h := hv i
    have h' := hv (finRotate (n+1) i)
    have h'' := hv (finRotate (n+1) (finRotate (n+1) i))
    intro he
    apply_fun Fin.val at he
    split_ifs at * <;> omega

theorem independent (w : Codes t u n m)
    (label : Fin a → Fin m → Fin r) (hi : ∀ i, Function.Injective (label i))
    (hn : ∀ {i j}, i ≠ j → ∀ x y, label i x ≠ label j y)
    (σ : Equiv.Perm (Fin a)) (h₁ : ∀ i, σ i ≠ i)
    (h₂ : ∀ i, σ (σ i) ≠ i) (h₃ : ∀ i, σ (σ (σ i)) ≠ i) (i : Fin a) :
    Function.Injective (Sum.elim (label (σ (σ (σ i))))
      (Sum.elim (label (σ (σ i))) (source w (label (σ i)) (label i)))) := by
  have hj := source_inj (w:=w) (hi (σ i)) (hi i) (hn (h₁ i))
  have hdis {v : Fin a} (h : v ≠ σ i) (h' : v ≠ i) (x : Fin m)
      (y : Index t u n) : label v x ≠ source w (label (σ i)) (label i) y := by
    rcases y with (l|l)|l
    · exact hn h _ _
    · exact hn h _ _
    exact hn h' _ _
  apply (hi _).sumElim ((hi _).sumElim hj (hdis (h₁ (σ i)) (h₂ i)))
  rintro x (y|y)
  · exact hn (h₁ (σ (σ i))) x y
  exact hdis (h₂ (σ i)) (h₃ i) x y

theorem grid (ha : 4 ≤ a) (hr : a*m=r) (hc : Cut b c r m t u n d) :
    GridSpan a b c r := by
  classical
  let σ := finRotate a
  let w : Codes t u n m := Fintype.equivFinOfCardEq
    (by simp only [Block,Right,Fintype.card_sum,Fintype.card_fin,hc.blocks])
  let e : Fin a × Fin m ≃ Fin r := Fintype.equivFinOfCardEq
    (by simp only [Fintype.card_prod,Fintype.card_fin,hr])
  let label : Fin a → Fin m → Fin r := fun i j => e (i,j)
  let owner : Fin r → Fin a := fun j => (e.symm j).1
  let block : Fin r → Block t u n := fun j => w.symm (e.symm j).2
  let color : Fin r → Fin a := fun j =>
    if leading (block j) then σ (σ (σ (owner j))) else σ (σ (owner j))
  let level : Fin r → ℕ := fun j =>
    if leading (block j) then j.val else r+j.val
  have hlevel : Function.Injective level := by
    intro i j he
    apply Fin.ext
    unfold level at he
    split_ifs at he <;> omega
  let P : Layout a r := ⟨owner,σ ∘ owner,color,centre ∘ block,level,hlevel⟩
  have ho (i : Fin a) (j : Fin m) : owner (label i j) = i := by simp [owner,label]
  have hb (i : Fin a) (x : Block t u n) : block (label i (w x)) = x := by simp [block,label]
  have hi (i : Fin a) : Function.Injective (label i) :=
    fun _ _ h => (Prod.mk.inj (e.injective h)).2
  have hn {i l : Fin a} (h : i ≠ l) (x y : Fin m) : label i x ≠ label l y :=
    fun he => h (Prod.mk.inj (e.injective he)).1
  have h₁ (i : Fin a) : σ i ≠ i := (rotate_ne (by omega) i).1
  have h₂ (i : Fin a) : σ (σ i) ≠ i := (rotate_ne (by omega) i).2
  have h₃ (i : Fin a) : σ (σ (σ i)) ≠ i := third_ne ha i
  have hs (i : Fin a) : Supply P b c d (σ (σ i)) (σ (σ (σ i))) w (label i) := by
    refine supply w (label i) (label (σ i)) hc.count
      ((hi _).sumElim (hi _) (hn (h₁ i))) ?_ ?_ ?_ hc.defect hc.firstSize hc.secondSize ?_ ?_ ?_
    · intros; simp only [P,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intros; simp only [P,Function.comp_apply,ho]
    · intros; simp only [P,Function.comp_apply,hb]
    · intros; simp only [P,color,ho,hb]
    intro j l
    simp only [P,level,red,blue,hb,leading,Sum.elim_inl,Sum.elim_inr,if_true,
      Bool.false_eq_true,if_false]
    omega
  have hall (g : Fin a) : Nonempty (Placement P b c g) := by
    obtain ⟨k,rfl⟩ := σ.surjective g
    obtain ⟨l,rfl⟩ := σ.surjective k
    obtain ⟨i,rfl⟩ := σ.surjective l
    refine receive (independent w label hi hn σ h₁ h₂ h₃ i) (ho _) ?_ ?_
      (combine (hs (σ i)) (hs i) rfl) hc
    · intros; simp only [P,ho]
    intros; simp only [P,Function.comp_apply,ho]
  exact grid_of_placements P (fun g => Classical.choice (hall g))

end

#print axioms independent
#print axioms grid

end RectangularH3.Packet.Duo
