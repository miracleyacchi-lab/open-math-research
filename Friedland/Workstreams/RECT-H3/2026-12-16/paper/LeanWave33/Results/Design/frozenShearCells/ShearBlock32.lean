import ShearChart32

namespace RectangularH3.ShortPencil.Steiner.Directed.Shear
noncomputable section

variable {I J : Type} {m : ℕ} [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem propagate (S : Space I J) (p : Fin 3 ↪ Fin m)
    (T : Fin 3 → (Fin 3 → ℂ) → I × J × Fin 3 → ℂ)
    (lin : ∀ (i : Fin 3) (x y z : ℂ) (a b c : Fin 3 → ℂ),
      T i (x • a+y • b+z • c) = x • T i a+y • T i b+z • T i c)
    (own : ∀ i, T i (moment (p i)) ∈ S)
    (link : ∀ b w, T (lo b) w + T (hi b) w ∈ S) :
    ∀ i w, T i w ∈ S := by
  have spread (k : Fin 3) : ∀ i, T i (moment (p k)) ∈ S := by
    let w := moment (p k)
    have center : T 1 w ∈ S := by
      unfold w
      fin_cases k
      · exact (S.add_mem_iff_right (own 0)).mp (link false _)
      · exact own 1
      · exact (S.add_mem_iff_left (own 2)).mp (link true _)
    intro i
    fin_cases i
    · exact (S.add_mem_iff_left center).mp (link false _)
    · exact center
    · exact (S.add_mem_iff_right center).mp (link true _)
  intro i w
  obtain ⟨x,y,z,rfl⟩ := three_dirs
    (p.injective.ne (by decide : (0:Fin 3)≠1)) (p.injective.ne (by decide : (0:Fin 3)≠2))
    (p.injective.ne (by decide : (1:Fin 3)≠2)) w
  rw [lin]
  exact S.add_mem (S.add_mem (S.smul_mem x (spread 0 i)) (S.smul_mem y (spread 1 i)))
    (S.smul_mem z (spread 2 i))

theorem rectangle (S : Space I J) (α : Fin 3 → I) (β : Bool → J)
    (p : Fin 3 ↪ Fin m) (q : Bool ↪ Fin m) (hne : ∀ i j, p i≠q j)
    (left : ∀ i j, cell (α i) (β j) (moment (p i)) ∈ S)
    (right : ∀ i j, cell (α i) (β j) (moment (q j)) ∈ S)
    (prod : ∀ b w, ten (two (α (lo b)) (α (hi b))) (two (β false) (β true)) w ∈ S) :
    ∀ i j w, cell (α i) (β j) w ∈ S := by
  let T (i : Fin 3) (w : Fin 3 → ℂ) := cell (α i) (β false) w + cell (α i) (β true) w
  have step := propagate S p T (by
    intro i x y z a b c
    funext k
    simp only [T,cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring)
    (fun i => S.add_mem (left i false) (left i true))
    (by
      intro b w
      convert prod b w using 1
      funext z
      simp only [T,cell,ten,two,Pi.add_apply]
      ring)
  intro i
  have H : cell (α i) (β false) (moment (q true)) ∈ S :=
    (S.add_mem_iff_left (right _ true)).mp (step i _)
  have K := three_cell S (α i) (β false) (hne i false) (hne i true)
    (q.injective.ne Bool.false_ne_true) (left i false) (right i false) H
  rintro (_|_) w
  · exact K w
  · exact (S.add_mem_iff_right (K w)).mp (step i w)

theorem rectPack (α : Fin 3 → I) (β : Bool → J)
    (p : Fin 3 ↪ Fin m) (q : Bool ↪ Fin m) (hne : ∀ i j, p i≠q j) :
    Pack 2 (fun S : Space I J =>
      (∀ i j, cell (α i) (β j) (moment (p i)) ∈ S) →
      (∀ i j, cell (α i) (β j) (moment (q j)) ∈ S) →
      ∀ i j w, cell (α i) (β j) w ∈ S) := by
  refine Pack.ofType Fintype.card_bool (fun b => two (α (lo b)) (α (hi b)))
    (fun _ => two (β false) (β true)) ?_
  exact fun S prod left right => rectangle S α β p q hne left right prod

theorem revPack (α : Bool → I) (β : Fin 3 → J)
    (p : Bool ↪ Fin m) (q : Fin 3 ↪ Fin m) (hne : ∀ i j, p i≠q j) :
    Pack 2 (fun S : Space I J =>
      (∀ i j, cell (α i) (β j) (moment (p i)) ∈ S) →
      (∀ i j, cell (α i) (β j) (moment (q j)) ∈ S) →
      ∀ i j w, cell (α i) (β j) w ∈ S) := by
  refine Pack.ofType Fintype.card_bool (fun _ => two (α false) (α true))
    (fun b => two (β (lo b)) (β (hi b))) ?_
  intro S prod left right i j w
  have H := rectangle (S.comap Tri.flip) β α q p (fun i j => (hne j i).symm)
    (fun i j => by simpa only [Submodule.mem_comap,cell,Tri.flip_ten] using right j i)
    (fun i j => by simpa only [Submodule.mem_comap,cell,Tri.flip_ten] using left j i)
    (fun b w => by simpa only [Submodule.mem_comap,Tri.flip_ten] using prod b w)
  simpa only [Submodule.mem_comap,cell,Tri.flip_ten] using H j i w

#print axioms propagate
#print axioms rectPack
#print axioms revPack
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear
