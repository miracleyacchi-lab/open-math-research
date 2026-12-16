import FoldDoubles34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double
variable {n g h f : ℕ}
abbrev Others (n g h : ℕ) := A n ⊕ Block g h × Fin 4
def outsider : Others n g h ↪ Owner n g h where
  toFun := Sum.map first id
  inj' := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (Sum.inl.inj ((labels n).injective (Sum.inl.inj e)))
    · cases e
    · cases e
    · exact congrArg Sum.inr (Sum.inr.inj e)

theorem is_foreign (x : Others n g h) : Foreign (outsider x) := by
  intro i b
  cases x with
  | inl j => exact (neAB j i b).symm
  | inr j => intro e;cases e

theorem last_pair (i j : B n) (ij : i≠j) (u : Owner n g h) :
    Pack 1 (fun S : T n g h f => Active S → Paid S i u ∧ Paid S j u) := by
  have ne (k : B n) : code (β (g:=g) (h:=h) k false)≠code (β k true) :=
    code_inj.ne (neB (by simp))
  have N (b c) : code (β (g:=g) (h:=h) i b)≠code (β j c) :=
    code_inj.ne (neB (fun e => ij (congrArg Prod.fst e)))
  refine Pack.one (two (xB i) (xB j)) (e (y u)) ?_
  intro S p H
  apply separate S (xB i) (xB j) (y u) (y u)
    (ne i) (N false false) (N false true) (N true false) (N true true) (ne j)
    (H.b i false _) (H.b i true _) (H.b j false _) (H.b j true _)
  intro w
  convert p w using 1
  funext v
  simp only [cell,ten,two,Pi.add_apply]
  ring

theorem rest2 :
    Pack ((2*pairs g h+1)*1+1) (fun S : T 0 g h f => Active S → ∀ i j, Paid S i (outsider j)) := by
  let K := 2*pairs g h+1
  let E : (Fin K × Bool ⊕ Unit) ≃ Others 0 g h := Fintype.equivOfCardEq (by
    simp only [K,Others,A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,Fintype.card_unit,pairs]
    omega)
  let U (k : Fin K) (b) := outsider (E (.inl (k,b)))
  have q (k : Fin K) : U k false≠U k true := by
    intro e
    exact Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj (E.injective (outsider.injective e))))
  have P (k : Fin K) := away (is_foreign _) (is_foreign _) (q k)
  have D := Pack.each (fun k : Fin K =>
    communal (f:=f) (by decide : (0:B 0)≠1) (P k _) (P k _))
  rw [Fintype.card_fin] at D
  have C := last_pair (f:=f) 0 1 (by decide) (outsider (E (.inr ())))
  apply (D.zip C).map
  rintro S ⟨p,r⟩ H i j
  obtain ⟨⟨k,b⟩|⟨⟩,rfl⟩ := E.surjective j
  · obtain ⟨⟨a,c⟩,⟨d,e⟩⟩ := p k H
    fin_cases i <;> cases b <;> assumption
  obtain ⟨a,b⟩ := r H
  fin_cases i <;> assumption

theorem rest3 :
    Pack ((pairs g h+1)*3+(1+1)) (fun S : T 1 g h f => Active S → ∀ i j, Paid S i (outsider j)) := by
  let K := pairs g h+1
  let E : (Fin K × Fin 4 ⊕ Unit) ≃ Others 1 g h := Fintype.equivOfCardEq (by
    simp only [K,Others,A,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_unit,Fintype.card_bool,pairs]
    omega)
  let U (k : Fin K) : Fin 4 ↪ Owner 1 g h := ⟨fun i => outsider (E (.inl (k,i))),
    fun _ _ e => congrArg Prod.snd (Sum.inl.inj (E.injective (outsider.injective e)))⟩
  have D := Pack.each (fun k : Fin K => quartet (f:=f) (U k) (fun _ => is_foreign _))
  rw [Fintype.card_fin] at D
  have C := last_pair (f:=f) 0 1 (by decide) (outsider (E (.inr ())))
  have G : Pack 1 (fun S : T 1 g h f => Paid S 2 (outsider (E (.inr ())))) :=
    Pack.one (e (xB 2)) (e (y (outsider (E (.inr ()))))) (fun _ h => h)
  apply (D.zip (C.zip G)).map
  rintro S ⟨p,r,v⟩ H i j
  obtain ⟨⟨k,b⟩|⟨⟩,rfl⟩ := E.surjective j
  · exact p k H i b
  obtain ⟨a,b⟩ := r H
  fin_cases i <;> assumption

#print axioms last_pair
#print axioms rest2
#print axioms rest3
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
