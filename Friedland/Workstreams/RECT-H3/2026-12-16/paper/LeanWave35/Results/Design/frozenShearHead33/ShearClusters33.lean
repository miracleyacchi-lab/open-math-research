import ShearDuo33
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section
variable {s d f : ℕ} {T : Type} [Fintype T]

theorem twin_local {u : ℕ} (a : Fin s) (r : Fin 3 ↪ Fin s) (ne : a∉Set.range r)
    (he : s=d+3*u+2) (i : Fin 3) (j : Col s d f) :
    Pack (d+u*2+1) (fun S : Lab s d f => Owned a S → Last S j r i) := by
  have hp : a∉Set.range ((complement i).trans r) := by
    rintro ⟨b,e⟩
    exact ne ⟨complement i b,e⟩
  have B := reserve (u:=u) a ((complement i).trans r) hp (by rw [Fintype.card_bool];exact he) j
  exact (B.zip (twin a r i j)).map (fun _ h H => h.2 H (h.1 H))

theorem twin_settle (r : Fin 3 ↪ Fin s) (p : T ↪ Fin 3) (j : T → Col s d f) :
    Pack 1 (fun S : Lab s d f => (∀ k, Last S (j k) r (p k)) → ∀ k, Done S (j k)) := by
  classical
  refine Pack.one (sumThree d r) (∑ k, e (j k)) ?_
  intro S prod H i
  let w := moment (r (p i))
  let F (k : T) := ten (sumThree d r) (e (j k)) w
  have extra : (∑ k ∈ Finset.univ.erase i, F k) ∈ S := by
    apply S.sum_mem
    intro k hk
    have ne := (Finset.mem_erase.mp hk).1
    exact (H k).1 (p i) (p.injective.ne ne.symm)
  apply (H i).2
  change F i ∈ S
  apply (S.add_mem_iff_left extra).mp
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  convert prod w using 1
  funext q
  simp only [F,ten,Finset.sum_apply,Finset.mul_sum,Finset.sum_mul]

theorem twin_group {u : ℕ} (a : Fin s) (r : Fin 3 ↪ Fin s) (ne : a∉Set.range r)
    (he : s=d+3*u+2) (p : T ↪ Fin 3) (j : T → Col s d f) :
    Pack (Fintype.card T*(d+u*2+1)+1) (fun S : Lab s d f => Owned a S → ∀ k, Done S (j k)) := by
  have sub := fun k : T => twin_local a r ne he (p k) (j k)
  have B := Pack.each sub
  exact (B.zip (twin_settle r p j)).map (fun _ h H => h.2 (fun i => h.1 i H))

#print axioms twin_local
#print axioms twin_settle
#print axioms twin_group
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
