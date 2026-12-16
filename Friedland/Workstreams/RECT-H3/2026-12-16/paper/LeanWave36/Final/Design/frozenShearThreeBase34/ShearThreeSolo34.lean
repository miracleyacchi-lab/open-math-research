import ShearSigned34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {f : ℕ}

def frame2 : Row 3 2 → ℂ :=
  sumThree 2 (Function.Embedding.refl _) - (e (.inr 0)+e (.inr 1))

theorem color2 (a i : Fin 3) (j : Col 3 2 f) :
    Pack 2 (fun S : Lab 3 2 f => Owned a S →
      ten frame2 (e j) (moment i) ∈ S ∧
      ((∀ w, ten frame2 (e j) w ∈ S) → Done S j)) := by
  let p := complement i
  apply ((tie 0 (p false) j).zip (tie 1 (p true) j)).map
  rintro S ⟨d,t⟩ H
  have key (w) : cell (.inl i) j w - ten frame2 (e j) w ∈ S := by
    convert S.add_mem (d w) (t w) using 1
    unfold frame2
    rw [sumThree_apply _ _ i]
    funext v
    simp only [p,Function.Embedding.refl_apply,ten,cell,Pi.add_apply,Pi.sub_apply]
    ring
  constructor
  · have x := S.sub_mem (H.oldRow i j) (key (moment i))
    rwa [sub_sub_cancel] at x
  intro M
  have known (w) : cell (.inl i) j w ∈ S := by
    simpa only [sub_add_cancel] using S.add_mem (key w) (M w)
  have anchor : ∀ w, cell (.inl a) j w ∈ S := by
    by_cases eq : a=i
    · rwa [eq]
    obtain ⟨b,e⟩ := other_color eq
    cases b
    · rw [←e];exact (d.resolve H (.inl e)).2
    rw [←e];exact (t.resolve H (.inl e)).2
  have U := d.resolve H (.inr anchor)
  have V := t.resolve H (.inr anchor)
  rintro (k|k)
  · by_cases eq : k=i
    · rwa [eq]
    obtain ⟨b,rfl⟩ := other_color eq
    cases b
    · exact U.2
    exact V.2
  fin_cases k
  · exact U.1
  exact V.1

theorem triple2 (a : Fin 3) (j : Fin 3 → Col 3 2 f) :
    Pack 8 (fun S : Lab 3 2 f => Owned a S → ∀ i, Done S (j i)) := by
  have block := Pack.each (fun i => color2 a i (j i))
  rw [Fintype.card_fin] at block
  have chain : Pack 2 (fun S : Lab 3 2 f => ∀ b w,
      ten frame2 (e (j (lo b))) w + ten frame2 (e (j (hi b))) w ∈ S) := by
    refine Pack.ofType Fintype.card_bool (fun _ => frame2)
      (fun b => two (j (lo b)) (j (hi b))) ?_
    intro S p b w
    convert p b w using 1
    funext v
    simp only [two,ten,Pi.add_apply]
    ring
  apply (block.zip chain).map
  rintro S ⟨U,V⟩ H i
  apply (U i H).2
  exact propagate S (Function.Embedding.refl _) (fun k w => ten frame2 (e (j k)) w)
    (by
      intro k x y z a b c
      funext v
      simp only [ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring)
    (fun k => (U k H).1) V i

#print axioms color2
#print axioms triple2
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
