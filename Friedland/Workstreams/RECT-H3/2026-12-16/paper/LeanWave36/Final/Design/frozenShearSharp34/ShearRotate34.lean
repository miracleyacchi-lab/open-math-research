import ShearProfile34
import ShearSolo33
namespace RectangularH3.ShortPencil.Steiner.Directed.Shear.Profile
noncomputable section
variable {s d f h u : ℕ}

/-- Pair of singleton residuals from the same column or different columns.
The crossed terms needed for the rotation are *only* head/free terms. -/
theorem rotate (P : Profile s d f h) (a : Fin s) (k : Fin h)
    (p : Bool ↪ Fin s) (ne : ∀ t b, p t≠P.shadow b) (j : Bool → Col s d f) :
    Pack 2 (fun S => P.Prepared a S → Owned a S →
      (∀ t b w, cell (.inl (P.shadow b)) (j t) w ∈ S) →
      (P.V k).Paid S ∧ ∀ t w, cell (.inl (p t)) (j t) w ∈ S) := by
  let A := fun t => off (p t) (j t)
  have hn (t) : (P.V k).tag≠(A t).tag := P.ne k (p t) (ne t)
  have hp : (A false).tag≠(A true).tag := fun e => p.injective.ne Bool.false_ne_true (Sum.inl.inj e)
  apply (Stub.star _ A hn hp).map
  intro S G B H known
  exact G ((B H).1 k) (fun t => H.oldRow _ _)
    (fun t => ⟨P.span S k _ (known t),(B H).2.1 k _ (ne t)⟩)

/-- One uncovered head debt and a column with two reserved rows. -/
theorem rotate_two (P : Profile s d f h) (a : Fin s) (hs : 5≤s)
    (he : s=d+3*u+2) (k : Fin h) (j : Col s d f) :
    Pack (d+u*2+2) (fun S => P.Prepared a S → Owned a S →
      (P.V k).Paid S ∧ Done S j) := by
  obtain ⟨p,hn,ne⟩ := P.palette a hs
  have A := reserve (u:=u) a p hn (by rw [Fintype.card_bool];exact he) j
  apply (A.zip (P.rotate a k p ne (fun _ => j))).map
  rintro S ⟨l,r⟩ B H
  have M := l H
  have R := r B H (fun _ b => M.2 _ (by rintro ⟨t,e⟩;exact ne t b e))
  exact ⟨R.1,M.done R.2⟩

/-- One uncovered head debt and two columns each with a reserved row. -/
theorem rotate_singles (P : Profile s d f 1) (a : Fin s) (hs : 5≤s)
    (he : s=d+3*u+1) (j : Bool → Col s d f) :
    Pack (2*(d+u*2)+2) (fun S => P.Prepared a S → Owned a S →
      FullHead a S ∧ ∀ b, Done S (j b)) := by
  obtain ⟨p,hn,ne⟩ := P.palette a hs
  have np (t) : a∉Set.range (Solo (p t)) := by rintro ⟨_,e⟩;exact hn ⟨t,e⟩
  have sub := fun t : Bool => reserve (u:=u) a (Solo (p t)) (np t)
    (by rw [Fintype.card_unit];exact he) (j t)
  have A := Pack.each sub
  rw [Fintype.card_bool] at A
  apply (A.zip (P.rotate a 0 p ne j)).map
  rintro S ⟨l,r⟩ B H
  have R := r B H (fun t b => (l t H).2 _ (by rintro ⟨_,e⟩;exact ne t b e))
  refine ⟨(B H).2.2 ?_,fun b => (l b H).done (fun _ => R.2 b)⟩
  intro k
  rw [Subsingleton.elim k 0]
  exact R.1

/-- Two unresolved head debts, one free column with a reserved row.
This time the free cell is the center of the star. -/
theorem rotate_single (P : Profile s d f 2) (a : Fin s) (hs : 5≤s)
    (he : s=d+3*u+1) (j : Col s d f) :
    Pack (d+u*2+2) (fun S => P.Prepared a S → Owned a S → FullHead a S ∧ Done S j) := by
  obtain ⟨p,hn,ne⟩ := P.palette a hs
  let i := p false
  have np : a∉Set.range (Solo i) := by rintro ⟨_,e⟩;exact hn ⟨false,e⟩
  have A := reserve (u:=u) a (Solo i) np (by rw [Fintype.card_unit];exact he) j
  let z : Bool → Fin 2 := fun b => if b then 1 else 0
  have ht := Stub.star (off i j) (fun b => P.V (z b)) (fun b => (P.ne (z b) i (ne false)).symm)
    (P.inj.ne (by simp [z] : z false≠z true))
  apply (A.zip ht).map
  rintro S ⟨l,r⟩ B H
  have nn : ∀ t b, Solo i t≠P.shadow b := fun _ => ne false
  have R := r (H.oldRow i j) (fun b => (B H).1 (z b))
    (fun b => let q := cross B H (z b) nn (l H) (); ⟨q.2,q.1⟩)
  refine ⟨(B H).2.2 ?_,(l H).done (fun _ => R.1)⟩
  intro k
  fin_cases k
  · exact R.2 false
  · exact R.2 true

#print axioms rotate_two
#print axioms rotate_singles
#print axioms rotate_single
end
end RectangularH3.ShortPencil.Steiner.Directed.Shear.Profile
