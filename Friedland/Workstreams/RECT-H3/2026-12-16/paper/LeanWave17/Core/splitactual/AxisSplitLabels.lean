import AxisSplitActual

/-! One collision can always be removed, keeping the physical pivot
labels fixed and introducing no new private collision. -/
namespace RectangularH3.AxisGraph.Split
open Nodal Gale
noncomputable section
variable {H S P : Type} [Fintype H] [Fintype S] [Fintype P] [DecidableEq H]
variable {a b d s R : ℕ}

def used (g : H → S → Fin R) (p : P → Fin R) :=
  Finset.univ.image (tag g p)

def Good (a b : ℕ) (p : P → Fin R) (M : H → P → ℂ) (g : H → S → Fin R) : Prop :=
  Feasible a b p M g ∧ (∀ i, Function.Injective (g i)) ∧
    (∀ i t j, g i t ≠ p j)

omit [Fintype H] [Fintype S] [Fintype P] [DecidableEq H] in
theorem collision {g : H → S → Fin R} {p : P → Fin R}
    (hp : Function.Injective p) (hg : ∀ i, Function.Injective (g i))
    (hd : ∀ i t j, g i t ≠ p j)
    (h : ¬ Function.Injective (tag g p)) :
    ∃ r k t u, k≠r ∧ g r t=g k u := by
  by_contra! hh
  apply h
  rintro (⟨r,t⟩|i) (⟨k,u⟩|j) he
  · have hk : k=r := Classical.byContradiction (fun hne => hh r k t u hne he)
    subst k
    rw [hg r he]
  · exact False.elim (hd r t j he)
  · exact False.elim (hd k u i he.symm)
  · exact congrArg Sum.inr (hp he)

omit [DecidableEq H] in
theorem used_mem (g : H → S → Fin R) (p : P → Fin R) (t : Pos H S P) :
    tag g p t ∈ used g p := Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [DecidableEq H] in
theorem pool_bound {g : H → S → Fin R} {p : P → Fin R} {v : Fin R}
    (hn : ¬ Function.Injective (tag g p)) (hv : v ∈ used g p)
    (hsize : Fintype.card H*Fintype.card S + Fintype.card P +
      (Fintype.card H*s).choose s ≤ R+1) :
    (Fintype.card H*s).choose s < Fintype.card ↥(((used g p).erase v)ᶜ) := by
  have hs : (used g p).card < Fintype.card (Pos H S P) := by
    rw [← Finset.card_univ]
    apply lt_of_le_of_ne Finset.card_image_le
    intro he
    have hi := Finset.card_image_iff.mp he
    exact hn (fun _ _ hh => hi (Finset.mem_univ _) (Finset.mem_univ _) hh)
  rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Finset.card_erase_of_mem hv]
  simp only [Pos,Fintype.card_sum,Fintype.card_prod] at hs
  have hpos := Finset.card_pos.mpr (show (used g p).Nonempty from ⟨v,hv⟩)
  omega

theorem grow (ha : 4 ≤ a) (hb : a ≤ b) (hR : a*b=R+(L a b+d))
    (hE : L a b+d=Fintype.card S*d+s) {p : P → Fin R} {M : H → P → ℂ}
    {g : H → S → Fin R} (hp : Function.Injective p) (h : Good a b p M g)
    (hn : ¬ Function.Injective (tag g p))
    (hsize : Fintype.card H*Fintype.card S + Fintype.card P +
      (Fintype.card H*s).choose s ≤ R+1) :
    ∃ g' : H → S → Fin R, Good a b p M g' ∧ (used g p).card < (used g' p).card := by
  classical
  obtain ⟨r,k,t,u,hkr,he⟩ := collision hp h.2.1 h.2.2 hn
  let v := g r t
  let B := (used g p).erase v
  let U := Bᶜ
  have hv : v ∈ used g p := used_mem g p (.inl (r,t))
  have hU (j : ↥U) : j.val ∉ B := Finset.mem_compl.mp j.property
  let e (j : ↥U) := Equiv.swap v j.val
  have hfix (j : ↥U) (y : Fin R) (hy : y ∈ B) : e j y=y :=
    Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hy).1 (fun h' => hU j (h' ▸ hy))
  have hfp (j : ↥U) (l : P) : e j (p l)=p l :=
    hfix j _ (Finset.mem_erase.mpr ⟨(h.2.2 r t l).symm,used_mem g p (.inr l)⟩)
  let f (j : ↥U) (i : H) := e j ∘ g i
  obtain ⟨i,j,hij,hF⟩ := switch ha hb hR hE p M f r
    (fun j => permute h.1 (e j) (hfp j)) (pool_bound hn hv hsize)
  let g' := fun l => if l=r then f j l else f i l
  refine ⟨g',⟨hF,?_,?_⟩,?_⟩
  · intro l
    unfold g'
    split <;> exact (Equiv.injective _).comp (h.2.1 l)
  · intro l a w
    have hh (y : ↥U) : f y l a ≠ p w :=
      fun h' => h.2.2 l a w ((e y).injective (h'.trans (hfp y w).symm))
    unfold g'
    split <;> exact hh _
  · have hi : i.val ∈ used g' p := by
      have h1 : g' k u=i.val := by
        simp only [g',if_neg hkr,f,Function.comp_apply,← he,e,v,Equiv.swap_apply_left]
      rw [← h1]
      exact used_mem g' p (.inl (k,u))
    have hj : j.val ∈ used g' p := by
      have h1 : g' r t=j.val := by
        simp only [g',if_true,f,Function.comp_apply,e,v,Equiv.swap_apply_left]
      rw [← h1]
      exact used_mem g' p (.inl (r,t))
    have hsub : B ⊆ used g' p := by
      intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hy).2
      have h1 : tag g' p z=tag g p z := by
        rcases z with ⟨l,a⟩|w
        · change g' l a=g l a
          unfold g'
          split <;> exact hfix _ _ hy
        · rfl
      rw [← h1]
      exact used_mem _ _ _
    have hs := Finset.card_le_card (Finset.insert_subset hi (Finset.insert_subset hj hsub))
    have hn' : i.val ∉ insert j.val B := by
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun hh => hij (Subtype.ext hh),hU i⟩
    rw [Finset.card_insert_of_notMem hn',Finset.card_insert_of_notMem (hU j)] at hs
    have hcard : B.card+1=(used g p).card := Finset.card_erase_add_one hv
    omega

#print axioms grow
end
end RectangularH3.AxisGraph.Split
