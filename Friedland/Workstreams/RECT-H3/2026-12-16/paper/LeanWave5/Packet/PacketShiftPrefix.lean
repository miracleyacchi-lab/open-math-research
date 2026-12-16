import PacketDuoSupply

/-!
# Non-uniform cross-rows on a two-coloured centre of arbitrary size

The kernel uses the *entire* m-label donor, modulo a p-label
predecessor of the destination. The ordered prefix of size d is taken
only after centre separation, and pulled back to the local indices.
-/
namespace RectangularH3.Packet.Shift
open Duo

noncomputable section
variable {a b c r m p d t u n : ℕ} {L : Layout a r}

theorem prefix_rows (w : Codes t u n m) (j : Fin m → Fin r) (piv : Fin p → Fin r)
    (hp : p ≤ b) (hj : Function.Injective (Sum.elim piv j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (piv l) = L.dest (j v))
    (hm : m = b-p+d) (hd : d<t+u)
    (hctr : ∀ x, L.center (j (w x)) = centre x) (v : Right t u) :
    ∃ S : Finset (Right t u), S.card = d ∧ v ∉ S ∧
      (∀ l ∈ S, ∀ y, y ≠ v → L.level (j (first w y)) ≤ L.level (j (first w l)) → y ∈ S) ∧
      (∀ l ∈ S, ProductRow L b c (win L (j (first w v)) (j (first w l)))
        (j (first w l)) (j (first w v))) := by
  have hi : Function.Injective (first w) := fun _ _ h => Sum.inl.inj (w.injective h)
  have hj' := (Sum.elim_injective.mp hj).2.1
  let A := Finset.univ.erase v
  have ha : d ≤ A.card := by
    simp only [A,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Right,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨S,hS,hc,hlo⟩ := ordered_subset (L.level ∘ j ∘ first w)
    (L.inj.comp (hj'.comp hi)) A d ha
  have hv : v ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  have ho' (l : Right t u) (hl : l ∈ S) (y : Right t u) (hne : y ≠ v)
      (hle : L.level (j (first w y)) ≤ L.level (j (first w l))) : y ∈ S :=
    hlo _ hl y (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩) hle
  refine ⟨S,hc,hv,ho',?_⟩
  let T := S.image (first w)
  have ht : T.card = d := (Finset.card_image_of_injective _ hi).trans hc
  obtain ⟨e,he⟩ := order_parts T ht hm
  intro l hl
  obtain ⟨x,hx⟩ := (he (first w l)).mpr (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
  rw [← hx]
  refine Allowed.plain (j (first w v)) j piv hp hj (ho _) (hf _) (hu _) e x ?_ ?_ ?_
  · rw [hx]
    exact hj'.ne (hi.ne (fun h => hv (h ▸ hl)))
  · rw [hx]
    simp [first,hctr,centre]
  intro y hy heq hle
  rw [hx] at hle
  obtain ⟨i,rfl⟩ := w.surjective y
  rcases i with i|i
  · have hne : i ≠ v := fun h => hy (congrArg (j ∘ first w) h)
    exact (he _).mpr (Finset.mem_image.mpr ⟨i,ho' l hl i hne hle,rfl⟩)
  simp [first,hctr,centre] at heq

theorem early_subset {S : Finset (Right t u)}
    (hc : S.card = d) (ht : t ≤ d)
    (h : ∀ i : Fin u, Sum.inr i ∈ S → ∀ y : Fin t, Sum.inl y ∈ S) :
    ∀ i : Fin t, Sum.inl i ∈ S := by
  let T : Finset (Right t u) := Finset.univ.image Sum.inl
  have hT : T.card = t := by
    simp only [T,Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ,
      Fintype.card_fin]
  by_cases he : S ⊆ T
  · have hs := Finset.eq_of_subset_of_card_le he (by omega)
    intro i
    rw [hs]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp he
  rcases x with x|x
  · exact absurd (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩) hn
  exact h x hx

theorem late_select {S : Finset (Right t u)} (v : Fin u)
    (hc : S.card = d) (hv : Sum.inr v ∉ S)
    (h : ∀ i : Fin t, Sum.inl i ∈ S) :
    ∃ f : Fin (d-t+1) ↪ Fin u, ∀ i, f i = v ∨ Sum.inr (f i) ∈ S := by
  let T : Finset (Right t u) := Finset.univ.image Sum.inl
  have hT : T.card = t := by
    simp only [T,Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ,
      Fintype.card_fin]
  have ht : T ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact h i
  let U := S \ T
  let R := insert (.inr v) U
  have hu : U.card = d-t := by rw [show U = _ from rfl,Finset.card_sdiff_of_subset ht,hc,hT]
  have hv' : Sum.inr v ∉ U := fun he => hv (Finset.mem_sdiff.mp he).1
  have hr : R.card = d-t+1 := by unfold R; rw [Finset.card_insert_of_notMem hv',hu]
  have he : ∀ x : ↥R, ∃ i : Fin u, Sum.inr i = x.val := by
    rintro ⟨x|x,hx⟩
    · obtain hx|hx := Finset.mem_insert.mp hx
      · cases hx
      exact absurd (Finset.mem_image.mpr ⟨x,Finset.mem_univ x,rfl⟩) (Finset.mem_sdiff.mp hx).2
    exact ⟨x,rfl⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext ((hf x).symm.trans ((congrArg Sum.inr he).trans (hf y)))
  let e : Fin (d-t+1) ≃ (↥R) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hr])).symm
  refine ⟨⟨f ∘ e,hi.comp e.injective⟩,fun i => ?_⟩
  change f (e i) = v ∨ Sum.inr (f (e i)) ∈ S
  obtain h'|h' := Finset.mem_insert.mp (e i).property
  · exact Or.inl (Sum.inr.inj ((hf (e i)).trans h'))
  rw [hf]
  exact Or.inr (Finset.mem_sdiff.mp h').1

end
#print axioms prefix_rows
#print axioms late_select
end RectangularH3.Packet.Shift
