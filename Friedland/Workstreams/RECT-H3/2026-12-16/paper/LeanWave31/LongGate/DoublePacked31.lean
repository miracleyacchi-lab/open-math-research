import DoubleRelease31

/-! Two pairs of double rows share one product. Reserve in each pair
a column owned by the other pair. Testing at the moment of either
reserved column isolates one of the second rows. The remaining two
first rows separate by their disjoint owner directions. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Double
noncomputable section
variable {n g h d f : ℕ} {S : Lab n g h d f}

def Complete (S : Lab n g h d f) (p : Block g h) :=
  ∀ i b w, cell (row p b) (y i) w ∈ S

def borrowed (p : Block g h) : Owner n g h := .inr (p,0)
theorem borrow {p q : Block g h} (e : p≠q) : Foreign p (borrowed (n:=n) q) := by
  intro i v
  exact e (congrArg Prod.fst (Sum.inr.inj v))

theorem own_free (H : Owned S) (p q : Block g h) (hpq : p≠q)
    (sum : ∀ w, (cell (row p false) (col q 0) w + cell (row p true) (col q 0) w) +
      (cell (row q false) (col p 0) w + cell (row q true) (col p 0) w) ∈ S) :
    ∀ w, cell (row p true) (col q 0) w ∈ S := by
  have ne {i j : Fin 4} (e : i≠j) : (Sum.inr (p,i) : Owner n g h) ≠ .inr (p,j) := by simpa using e
  have N (i : Fin 4) := borrow (n:=n) hpq i
  apply four_cell S _ _ (code_inj.ne (ne (by decide : (2:Fin 4)≠3)))
    (code_inj.ne (N 2)) (code_inj.ne (ne (by decide)))
    (code_inj.ne (N 3)) (code_inj.ne (ne (by decide : (3:Fin 4)≠0))) (code_inj.ne (N 0)).symm
    (H.block p 2 _) (H.block p 3 _) (H.right _ (borrowed q))
  have a : cell (row p false) (col q 0) (dir (borrowed p)) ∈ S := H.block p 0 _
  have b := S.add_mem (H.right (row q false) (borrowed p)) (H.right (row q true) (borrowed p))
  exact (S.add_mem_iff_right a).mp ((S.add_mem_iff_left b).mp (sum _))

theorem packed (p q : Block g h) (hpq : p≠q) :
    Pack (load n g h+load n g h+1) (fun S : Lab n g h d f => Owned S →
      Complete S p ∧ Complete S q) := by
  have left := release_except (n:=n) (d:=d) (f:=f) p (borrowed q) (borrow hpq)
  have right := release_except (n:=n) (d:=d) (f:=f) q (borrowed p) (borrow hpq.symm)
  let X : Row n g h d → ℂ := two (row p false) (row p true) + two (row q false) (row q true)
  let Y : Col n g h f → ℂ := two (col p 0) (col q 0)
  have z : Pack 1 (fun S : Lab n g h d f => ∀ w, ten X Y w ∈ S) :=
    Pack.one X Y (fun _ u => u)
  apply ((left.zip right).zip z).map
  rintro S ⟨⟨l,r⟩,prod⟩ H
  have hp := l H
  have hq := r H
  have npq := (borrow (n:=n) hpq 0)
  have nqp := (borrow (n:=n) hpq.symm 0)
  have sum (w) : (cell (row p false) (col q 0) w + cell (row p true) (col q 0) w) +
      (cell (row q false) (col p 0) w + cell (row q true) (col p 0) w) ∈ S := by
    have own := S.add_mem (S.add_mem (hp _ npq false w) (hp _ npq true w))
      (S.add_mem (hq _ nqp false w) (hq _ nqp true w))
    apply (S.add_mem_iff_left own).mp
    convert prod w using 1
    funext v
    simp only [X,Y,cell,ten,two,col,y,Pi.add_apply]
    ring
  have A := own_free H p q hpq sum
  have B := own_free H q p hpq.symm (by intro w; rw [add_comm]; exact sum w)
  have step (w) : cell (row p false) (col q 0) w + cell (row q false) (col p 0) w ∈ S := by
    apply (S.add_mem_iff_left (S.add_mem (A w) (B w))).mp
    rw [add_add_add_comm]
    exact sum w
  have ne {i j : Fin 4} (e : i≠j) (u : Block g h) :
      (Sum.inr (u,i) : Owner n g h) ≠ .inr (u,j) := by simpa using e
  have cross (i j : Fin 4) : (Sum.inr (p,i) : Owner n g h) ≠ .inr (q,j) :=
    fun e => hpq (congrArg Prod.fst (Sum.inr.inj e))
  have K := separate S (row p false) (row q false) (col q 0) (col p 0)
    (code_inj.ne (ne (by decide : (0:Fin 4)≠1) p)) (code_inj.ne (cross 0 0)) (code_inj.ne (cross 0 1))
    (code_inj.ne (cross 1 0)) (code_inj.ne (cross 1 1)) (code_inj.ne (ne (by decide) q))
    (H.block p 0 _) (H.block p 1 _) (H.block q 0 _) (H.block q 1 _) step
  constructor
  · intro i
    by_cases hi : i=borrowed q
    · subst i; rintro (_|_)
      · exact K.1
      · exact A
    exact hp i hi
  · intro i
    by_cases hi : i=borrowed p
    · subst i; rintro (_|_)
      · exact K.2
      · exact B
    exact hq i hi

theorem solo (p : Block g h) :
    Pack (load n g h+1) (fun S : Lab n g h d f => Owned S → Complete S p) := by
  let u : Owner n g h := .inl 0
  have initial := release_except (d:=d) (f:=f) p u (by intro i; simp [u])
  let X : Row n g h d → ℂ := two (row p false) (row p true)
  let Y : Col n g h f → ℂ := e (y u)
  have z : Pack 1 (fun S : Lab n g h d f => ∀ w, ten X Y w ∈ S) :=
    Pack.one X Y (fun _ t => t)
  apply (initial.zip z).map
  rintro S ⟨h',prod⟩ H i
  by_cases hi : i=u
  · rw [hi]
    apply H.four
    intro w
    convert prod w using 1
    funext v
    simp only [cell,ten,X,Y,two,Pi.add_apply]
    ring
  exact h' H i hi

abbrev headCost (n g h : ℕ) := g*(load n g h+load n g h+1)+h*(load n g h+1)
theorem full_double : Pack (headCost n g h)
    (fun S : Lab n g h d f => Owned S → ∀ p, Complete S p) := by
  have L := Pack.each (R:=fun i : Fin g => fun S : Lab n g h d f => Owned S →
      Complete S (.inl (i,false)) ∧ Complete S (.inl (i,true)))
    (fun i => packed _ _ (by simp))
  have R := Pack.each (R:=fun i : Fin h => fun S : Lab n g h d f => Owned S →
      Complete S (.inr i)) (fun i => solo _)
  apply Pack.with_count _ (show Fintype.card (Fin g)*(load n g h+load n g h+1) +
      Fintype.card (Fin h)*(load n g h+1) = headCost n g h by simp [headCost])
  apply (L.zip R).map
  rintro S ⟨l,r⟩ H (⟨i,b⟩|i)
  · cases b
    · exact (l i H).1
    · exact (l i H).2
  · exact r i H

#print axioms packed
#print axioms solo
#print axioms full_double
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Double
