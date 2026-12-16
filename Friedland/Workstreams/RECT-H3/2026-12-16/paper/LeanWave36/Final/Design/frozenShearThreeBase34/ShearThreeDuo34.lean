import ShearSigned34
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {f : ℕ}

def frame1 : Row 3 1 → ℂ := sumThree 1 (Function.Embedding.refl _) - e (.inr 0)
def Last1 (S : Lab 3 1 f) (j : Col 3 1 f) (i : Fin 3) :=
  (∀ k, k≠i → ten frame1 (e j) (moment k) ∈ S) ∧
  (ten frame1 (e j) (moment i) ∈ S → Done S j)

theorem color1 (a i : Fin 3) (j : Col 3 1 f) :
    Pack 2 (fun S : Lab 3 1 f => Owned a S → Last1 S j i) := by
  let p := complement i
  let u := p false
  let v := p true
  have dif : Pack 1 (fun S : Lab 3 1 f =>
      ∀ w, cell (.inl u) j w - cell (.inl v) j w ∈ S) := by
    refine Pack.one (e (.inl u)-e (.inl v)) (e j) ?_
    intro S prod w
    convert prod w using 1
    funext q
    simp only [cell,ten,Pi.sub_apply]
    ring
  apply (dif.zip (tie 0 i j)).map
  rintro S ⟨dif,d⟩ H
  have sum (w : Fin 3 → ℂ) :
      ten frame1 (e j) w + (cell (.inr 0) j w-cell (.inl i) j w) =
        cell (.inl u) j w+cell (.inl v) j w := by
    unfold frame1
    rw [sumThree_apply _ _ i]
    funext q
    simp only [u,v,p,Function.Embedding.refl_apply,cell,ten,Pi.add_apply,Pi.sub_apply]
    ring
  have uv : cell (.inl u) j (moment v) ∈ S := by
    have h := S.add_mem (dif (moment v)) (H.oldRow v j)
    rwa [sub_add_cancel] at h
  have vu : cell (.inl v) j (moment u) ∈ S := by
    have h := S.sub_mem (H.oldRow u j) (dif (moment u))
    rwa [sub_sub_cancel] at h
  constructor
  · intro k e
    apply (S.add_mem_iff_left (d _)).mp
    rw [sum]
    obtain ⟨b,rfl⟩ := other_color e
    cases b
    · exact S.add_mem (H.oldRow u j) vu
    · exact S.add_mem uv (H.oldRow v j)
  intro M
  have add := S.add_mem M (d (moment i))
  rw [sum] at add
  have two : (2:ℂ) • cell (.inl u) j (moment i) ∈ S := by
    rw [two_smul]
    convert S.add_mem add (dif (moment i)) using 1
    abel
  have u0 := S.smul_mem (2:ℂ)⁻¹ two
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)] at u0
  have all := three_cell S (.inl u) j (p.injective.ne Bool.false_ne_true)
    (omit_color i false) (omit_color i true) (H.oldRow u j) uv u0
  have known (z : Fin 3) (h : z≠i) : ∀ w, cell (.inl z) j w ∈ S := by
    obtain ⟨b,rfl⟩ := other_color h
    cases b
    · exact all
    intro w
    have A := S.sub_mem (all w) (dif w)
    rwa [sub_sub_cancel] at A
  have K := d.resolve H (by by_cases h : i=a;exact .inl h;exact .inr (known a (Ne.symm h)))
  rintro (z|z)
  · by_cases e : z=i
    · rw [e];exact K.2
    exact known z e
  rw [Subsingleton.elim z 0]
  exact K.1

theorem triple1 (a : Fin 3) (j : Fin 3 → Col 3 1 f) :
    Pack 7 (fun S : Lab 3 1 f => Owned a S → ∀ i, Done S (j i)) := by
  have sub := Pack.each (fun i => color1 a i (j i))
  rw [Fintype.card_fin] at sub
  have X : Pack 1 (fun S : Lab 3 1 f => ∀ w, ten frame1 (∑ k, e (j k)) w ∈ S) :=
    Pack.one frame1 (∑ k, e (j k)) (fun _ p => p)
  apply (sub.zip X).map
  rintro S ⟨u,prod⟩ H i
  let w := moment i
  let F (k : Fin 3) := ten frame1 (e (j k)) w
  have extra : (∑ k ∈ Finset.univ.erase i, F k) ∈ S := by
    apply S.sum_mem
    intro k hk
    exact (u k H).1 i (Finset.mem_erase.mp hk).1.symm
  apply (u i H).2
  change F i ∈ S
  apply (S.add_mem_iff_left extra).mp
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  convert prod w using 1
  funext q
  simp only [F,ten,Finset.sum_apply,Finset.mul_sum,Finset.sum_mul]

#print axioms color1
#print axioms triple1
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
