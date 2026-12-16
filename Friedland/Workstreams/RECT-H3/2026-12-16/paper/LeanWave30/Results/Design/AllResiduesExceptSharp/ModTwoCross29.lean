import DirectedHead27

/-! A two-label 3-by-2 block. Chain the sums of both cells at each row,
then remove one of the column moments to recover the other cell. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.ModTwo
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {t : ℕ}

theorem cross_block (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin t → I) (β : Fin t → J) (p : Fin 3 ↪ Fin t)
    {u v : Fin t} (hu : ∀ i, p i≠u) (hv : ∀ i, p i≠v) (huv : u≠v)
    (left : ∀ i j, cell (α i) j (moment i) ∈ S)
    (right : ∀ i j, cell i (β j) (moment j) ∈ S)
    (prod : ∀ b w, ten (two (α (p (lo b))) (α (p (hi b)))) (two (β u) (β v)) w ∈ S) :
    ∀ i w, cell (α (p i)) (β u) w ∈ S ∧ cell (α (p i)) (β v) w ∈ S := by
  let T (i : Fin 3) (w : Fin 3 → ℂ) := cell (α (p i)) (β u) w + cell (α (p i)) (β v) w
  have own (i : Fin 3) : T i (moment (p i)) ∈ S := S.add_mem (left _ _) (left _ _)
  have link (b w) : T (lo b) w + T (hi b) w ∈ S := by
    convert prod b w using 1
    funext z
    simp only [T,cell,ten,two,Pi.add_apply]
    ring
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
  have aggregate (i : Fin 3) (w) : T i w ∈ S := by
    obtain ⟨x,y,z,rfl⟩ := three_dirs
      (p.injective.ne (by decide : (0:Fin 3)≠1)) (p.injective.ne (by decide : (0:Fin 3)≠2))
      (p.injective.ne (by decide : (1:Fin 3)≠2)) w
    convert S.add_mem (S.add_mem (S.smul_mem x (spread 0 i)) (S.smul_mem y (spread 1 i)))
      (S.smul_mem z (spread 2 i)) using 1
    funext r
    simp only [T,cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  intro i w
  have H : cell (α (p i)) (β u) (moment v) ∈ S :=
    (S.add_mem_iff_left (right _ v)).mp (aggregate i _)
  have K := three_cell S (α (p i)) (β u) (hu i) (hv i) huv (left _ _) (right _ _) H w
  exact ⟨K,(S.add_mem_iff_right K).mp (aggregate i w)⟩

theorem reverse_block (S : Submodule ℂ (I × J × Fin 3 → ℂ))
    (α : Fin t → I) (β : Fin t → J) (p : Fin 3 ↪ Fin t)
    {u v : Fin t} (hu : ∀ i, p i≠u) (hv : ∀ i, p i≠v) (huv : u≠v)
    (left : ∀ i j, cell (α i) j (moment i) ∈ S)
    (right : ∀ i j, cell i (β j) (moment j) ∈ S)
    (prod : ∀ b w, ten (two (α u) (α v)) (two (β (p (lo b))) (β (p (hi b)))) w ∈ S) :
    ∀ i w, cell (α u) (β (p i)) w ∈ S ∧ cell (α v) (β (p i)) w ∈ S := by
  have h := cross_block (S.comap Tri.flip) β α p hu hv huv
    (fun i j => by simpa only [Submodule.mem_comap,cell,Tri.flip_ten] using right j i)
    (fun i j => by simpa only [Submodule.mem_comap,cell,Tri.flip_ten] using left j i)
    (fun b w => by simpa only [Submodule.mem_comap,Tri.flip_ten] using prod b w)
  simpa only [Submodule.mem_comap,cell,Tri.flip_ten] using h

#print axioms cross_block
#print axioms reverse_block
end
end RectangularH3.ShortPencil.Steiner.Directed.ModTwo
