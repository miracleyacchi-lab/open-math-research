import DoubleChart31

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Double
noncomputable section
variable {n g h d f : ℕ} {S : Lab n g h d f}

def pairSum (p : Block g h) (u v : Bool → Col n g h f) (b : Bool) (w : Fin 4 → ℂ) :
    Row n g h d × Col n g h f × Fin 4 → ℂ :=
  cell (row p b) (u b) w + cell (row p b) (v b) w

/-- The pair of owner moments in each row separates that row's two-cell sum
from the other row. The two columns need not be the same in the two rows. -/
theorem Owned.rowSums (H : Owned S) (p : Block g h) (u v : Bool → Col n g h f)
    (prod : ∀ w, pairSum p u v false w + pairSum p u v true w ∈ S) :
    ∀ b w, pairSum p u v b w ∈ S := by
  let z := blockMark n p
  have own (i : Fin 4) : pairSum p u v (bit i) (mark (z i)) ∈ S :=
    S.add_mem (H.block p i _) (H.block p i _)
  have step (b : Bool) (i : Fin 4) : pairSum p u v b (mark (z i)) ∈ S := by
    by_cases e : b=bit i
    · rw [e]; exact own i
    have ho := own i
    revert e
    cases b <;> cases e' : bit i
    · exact fun e => (e rfl).elim
    · rw [e'] at ho; exact fun _ => (S.add_mem_iff_left ho).mp (prod _)
    · rw [e'] at ho; exact fun _ => (S.add_mem_iff_right ho).mp (prod _)
    · exact fun e => (e rfl).elim
  intro b w
  have ne {a b : Fin 4} (e : a≠b) : z a≠z b := z.injective.ne e
  obtain ⟨x,y,z',t,rfl⟩ := four_dirs
    (ne (show (0:Fin 4)≠1 by decide)) (ne (show (0:Fin 4)≠2 by decide))
    (ne (show (0:Fin 4)≠3 by decide)) (ne (show (1:Fin 4)≠2 by decide))
    (ne (show (1:Fin 4)≠3 by decide)) (ne (show (2:Fin 4)≠3 by decide)) w
  convert S.add_mem (S.add_mem (S.add_mem (S.smul_mem x (step b 0)) (S.smul_mem y (step b 1)))
    (S.smul_mem z' (step b 2))) (S.smul_mem t (step b 3)) using 1
  funext v
  simp only [pairSum,cell,ten,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Owned.release (H : Owned S) (p : Block g h) {i j : Fin 4} {b : Bool}
    (e : i≠j) (hi : bit i=b) (hj : bit j=b)
    {u v : Owner n g h} (huv : u≠v)
    (iu : Sum.inr (p,i)≠u) (iv : Sum.inr (p,i)≠v)
    (ju : Sum.inr (p,j)≠u) (jv : Sum.inr (p,j)≠v)
    (link : ∀ w, cell (row p b) (y u) w + cell (row p b) (y v) w ∈ S) :
    (∀ w, cell (row p b) (y u) w ∈ S) ∧ (∀ w, cell (row p b) (y v) w ∈ S) := by
  have hu := H.block p i (y u)
  have hv := H.block p j (y u)
  rw [hi] at hu
  rw [hj] at hv
  have ne : (Sum.inr (p,i) : Owner n g h) ≠ .inr (p,j) := by simpa using e
  have h := four_cell S (row p b) (y u) (code_inj.ne ne) (code_inj.ne iu) (code_inj.ne iv)
    (code_inj.ne ju) (code_inj.ne jv) (code_inj.ne huv)
    hu hv (H.right _ _) ((S.add_mem_iff_left (H.right _ v)).mp (link _))
  exact ⟨h,fun w => (S.add_mem_iff_right (h w)).mp (link w)⟩

def Foreign (p : Block g h) (u : Owner n g h) := ∀ i : Fin 4, Sum.inr (p,i)≠u

theorem foreign_pair (p : Block g h) (u v : Owner n g h) (hu : Foreign p u)
    (hv : Foreign p v) (hne : u≠v) :
    Pack 1 (fun S : Lab n g h d f => Owned S → ∀ b,
      (∀ w, cell (row p b) (y u) w ∈ S) ∧ (∀ w, cell (row p b) (y v) w ∈ S)) := by
  refine Pack.one (two (row p false) (row p true)) (two (y u) (y v)) ?_
  intro S prod H
  have links := H.rowSums p (fun _ => y u) (fun _ => y v) (by
    intro w
    convert prod w using 1
    funext k
    simp only [pairSum,cell,ten,two,Pi.add_apply]
    ring)
  rintro (_|_)
  · exact H.release p (by decide : (0:Fin 4)≠1) rfl rfl hne (hu _) (hv _) (hu _) (hv _) (links false)
  · exact H.release p (by decide : (2:Fin 4)≠3) rfl rfl hne (hu _) (hv _) (hu _) (hv _) (links true)

theorem own_pair (p : Block g h) :
    Pack 1 (fun S : Lab n g h d f => Owned S → ∀ b i w,
      cell (row p b) (col p i) w ∈ S) := by
  refine Pack.one (two (row p false) (row p true))
    (two (col p 0) (col p 1)+two (col p 2) (col p 3)) ?_
  intro S prod H
  let u : Bool → Col n g h f := fun b => if b then col p 0 else col p 2
  let v : Bool → Col n g h f := fun b => if b then col p 1 else col p 3
  have links := H.rowSums p u v (by
    intro w
    have diag := S.add_mem (S.add_mem (H.diag (.inr (p,0)) w) (H.diag (.inr (p,1)) w))
      (S.add_mem (H.diag (.inr (p,2)) w) (H.diag (.inr (p,3)) w))
    apply (S.add_mem_iff_left diag).mp
    convert prod w using 1
    funext k
    simp only [pairSum,cell,ten,two,Pi.add_apply,u,v,x,y,col,bit,Bool.false_eq_true,if_false,if_true]
    norm_num
    ring)
  have ne {i j : Fin 4} (e : i≠j) : (Sum.inr (p,i) : Owner n g h) ≠ .inr (p,j) := by simpa using e
  have A := H.release p (b:=false) (by decide : (0:Fin 4)≠1) rfl rfl
    (ne (by decide : (2:Fin 4)≠3)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (links false)
  have B := H.release p (b:=true) (by decide : (2:Fin 4)≠3) rfl rfl
    (ne (by decide : (0:Fin 4)≠1)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (links true)
  rintro (_|_) i <;> fin_cases i
  · exact H.diag (.inr (p,0))
  · exact H.diag (.inr (p,1))
  · exact A.1
  · exact A.2
  · exact B.1
  · exact B.2
  · exact H.diag (.inr (p,2))
  · exact H.diag (.inr (p,3))

#print axioms Owned.rowSums
#print axioms foreign_pair
#print axioms own_pair
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Double
