import DoubleChart31

/-! Two old rows against four new columns use two signed rectangles.
Three old rows against four new columns use two such rectangles and
two diagonals whose cross terms were already paid. -/
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Double
noncomputable section
variable {n g h d f : ℕ} {S : Lab n g h d f}

def Done (S : Lab n g h d f) (p : Block g h) (a : Point n) (i : Fin 4) :=
  ∀ w, cell (.inl a) (col p i) w ∈ S

theorem diagonal (H : Owned S) (p : Block g h)
    {a b : Point n} {i j : Fin 4} (hab : a≠b) (hij : i≠j)
    (prod : ∀ w, cell (.inl a) (col p i) w + cell (.inl b) (col p j) w ∈ S) :
    Done S p a i ∧ Done S p b j := by
  let A (a : Point n) : Owner n g h := .inl a
  let B (i : Fin 4) : Owner n g h := .inr (p,i)
  have cross (a i) : A a≠B i := by intro e; cases e
  exact separate S (.inl a) (.inl b) (col p i) (col p j)
    (code_inj.ne (cross a i)) (code_inj.ne (show A a≠A b by simpa [A] using hab))
    (code_inj.ne (cross a j)) (code_inj.ne (cross b i).symm)
    (code_inj.ne (show B i≠B j by simpa [B] using hij)) (code_inj.ne (cross b j))
    (H.oldRow a _) (H.right _ (.inr (p,i))) (H.oldRow b _) (H.right _ (.inr (p,j))) prod

theorem square (p : Block g h) {a b : Point n} {i j : Fin 4} (hab : a≠b) (hij : i≠j) :
    Pack 2 (fun S : Lab n g h d f => Owned S →
      (Done S p a i ∧ Done S p b j) ∧ (Done S p a j ∧ Done S p b i)) := by
  refine Pack.ofType Fintype.card_bool (sign (.inl a) (.inl b)) (sign (col p i) (col p j)) ?_
  intro S prod H
  constructor
  · apply diagonal H p hab hij
    intro w
    convert S.smul_mem (2:ℂ)⁻¹ (S.add_mem (prod false w) (prod true w)) using 1
    funext z
    simp only [cell,ten,sign,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Bool.false_eq_true,if_false,if_true]
    ring
  · apply diagonal H p hab hij.symm
    intro w
    convert S.smul_mem (2:ℂ)⁻¹ (S.sub_mem (prod false w) (prod true w)) using 1
    funext z
    simp only [cell,ten,sign,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Bool.false_eq_true,if_false,if_true]
    ring

theorem diagonal_one (p : Block g h) {a b : Point n} {i j : Fin 4}
    (hab : a≠b) (hij : i≠j) :
    Pack 1 (fun S : Lab n g h d f => Owned S → Done S p a j → Done S p b i →
      Done S p a i ∧ Done S p b j) := by
  refine Pack.one (two (.inl a) (.inl b)) (two (col p i) (col p j)) ?_
  intro S prod H aj bi
  apply diagonal H p hab hij
  intro w
  apply (S.add_mem_iff_left (S.add_mem (aj w) (bi w))).mp
  convert prod w using 1
  funext z
  simp only [cell,ten,two,Pi.add_apply]
  ring

theorem two_four_cross (p : Block g h) (a : Bool ↪ Point n) :
    Pack 4 (fun S : Lab n g h d f => Owned S → ∀ k i, Done S p (a k) i) := by
  have A := square (d:=d) (f:=f) p (a.injective.ne Bool.false_ne_true) (by decide : (0:Fin 4)≠1)
  have B := square (d:=d) (f:=f) p (a.injective.ne Bool.false_ne_true) (by decide : (2:Fin 4)≠3)
  apply (A.zip B).map
  rintro S ⟨l,r⟩ H
  obtain ⟨⟨a0,b1⟩,⟨a1,b0⟩⟩ := l H
  obtain ⟨⟨a2,b3⟩,⟨a3,b2⟩⟩ := r H
  rintro (_|_) i <;> fin_cases i <;> assumption

theorem three_four_cross (p : Block g h) (a : Fin 3 ↪ Point n) :
    Pack 6 (fun S : Lab n g h d f => Owned S → ∀ k i, Done S p (a k) i) := by
  have ne {i j : Fin 3} (hij : i≠j) : a i≠a j := a.injective.ne hij
  have A := square (d:=d) (f:=f) p (ne (by decide : (0:Fin 3)≠1)) (by decide : (0:Fin 4)≠1)
  have B := square (d:=d) (f:=f) p (ne (by decide : (1:Fin 3)≠2)) (by decide : (2:Fin 4)≠3)
  have C := diagonal_one (d:=d) (f:=f) p (ne (by decide : (0:Fin 3)≠2)) (by decide : (2:Fin 4)≠0)
  have D := diagonal_one (d:=d) (f:=f) p (ne (by decide : (0:Fin 3)≠2)) (by decide : (3:Fin 4)≠1)
  apply ((A.zip B).zip (C.zip D)).map
  rintro S ⟨⟨l,r⟩,⟨c,d'⟩⟩ H
  obtain ⟨⟨a0,b1⟩,⟨a1,b0⟩⟩ := l H
  obtain ⟨⟨b2,c3⟩,⟨b3,c2⟩⟩ := r H
  obtain ⟨a2,c0⟩ := c H a0 c2
  obtain ⟨a3,c1⟩ := d' H a1 c3
  intro k i
  fin_cases k <;> fin_cases i <;> assumption

theorem cross_four (p : Block g h) :
    Pack (2*size n) (fun S : Lab n g h d f => Owned S → ∀ i j, Done S p i j) := by
  let T := Fin (2*(n+1))
  let E : (Fin 3 ⊕ T × Bool) ≃ Point n := Fintype.equivOfCardEq (by
    simp only [T,Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,size]
    omega)
  let a : Fin 3 ↪ Point n := ⟨fun i => E (.inl i),fun _ _ e => Sum.inl.inj (E.injective e)⟩
  let b (k : T) : Bool ↪ Point n := ⟨fun i => E (.inr (k,i)),
    fun _ _ e => congrArg Prod.snd (Sum.inr.inj (E.injective e))⟩
  have A := three_four_cross (d:=d) (f:=f) p a
  have B := Pack.each (R:=fun k : T => fun S : Lab n g h d f => Owned S →
    ∀ i j, Done S p (b k i) j) (fun k => two_four_cross p (b k))
  apply Pack.with_count _ (show 6+Fintype.card T*4=2*size n by
    simp only [T,Fintype.card_fin,size];omega)
  apply (A.zip B).map
  rintro S ⟨l,r⟩ H i
  obtain ⟨k|⟨j,k⟩,rfl⟩ := E.surjective i
  · exact l H k
  · exact r j H k

theorem full_cross :
    Pack (pairs g h*(2*size n))
      (fun S : Lab n g h d f => Owned S → ∀ p i j, Done S p i j) := by
  rw [←card_block]
  exact (Pack.each (R:=fun p : Block g h => fun S : Lab n g h d f => Owned S →
    ∀ i j, Done S p i j) cross_four).map (fun _ H h p => H p h)

#print axioms two_four_cross
#print axioms three_four_cross
#print axioms full_cross
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Double
