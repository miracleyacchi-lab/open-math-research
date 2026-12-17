import PaperTwoMarkConormal74
open scoped BigOperators
namespace RectangularH3.Paper
section
variable {K : Type*} [Field K]
variable {a b : ℕ}
abbrev MarkedTag75 (a b : ℕ) := Fin 2 ⊕ (Fin (a-2) × Fin (b-2))
abbrev MarkedVar75 (a b : ℕ) := MarkedTag75 a b × (Fin a ⊕ Fin b)

noncomputable def movingTwoRows75 : Matrix (PairCell74 a b) (PairCell74 a b)
    (MvPolynomial (MarkedVar75 a b) K) :=
  Matrix.of fun p q =>
    if h : p.1.val<2 then
      MvPolynomial.X (Sum.inl ⟨p.1.val,h⟩,Sum.inl q.1) *
          (if q.2=p.2 then 1 else 0)
    else if h' : p.2.val<2 then
      (if q.1=p.1 then 1 else 0) *
          MvPolynomial.X (Sum.inl ⟨p.2.val,h'⟩,Sum.inr q.2)
    else
      MvPolynomial.X (Sum.inr (unpad74 p (fun hh => hh.elim h h')),Sum.inl q.1) *
        MvPolynomial.X (Sum.inr (unpad74 p (fun hh => hh.elim h h')),Sum.inr q.2)

def movingTwoSeed75 (ha : 2≤a) (hb : 2≤b) : MarkedVar75 a b → K :=
  fun s => match s.1 with
  | Sum.inl i => Sum.elim (fun j => if j=labelPad74 ha i then 1 else 0)
                       (fun j => if j=labelPad74 hb i then 1 else 0) s.2
  | Sum.inr p => twoMark_seed74 ha hb (p,s.2)

private theorem eval_moving_seed_entry75 (ha : 2≤a) (hb : 2≤b) (p q : PairCell74 a b) :
    MvPolynomial.eval (movingTwoSeed75 ha hb) (movingTwoRows75 p q) =
        (if q.1=p.1 then (1:K) else 0) * (if q.2=p.2 then 1 else 0) := by
  by_cases h : p.1.val<2
  · simp only [movingTwoRows75,Matrix.of_apply,dif_pos h,map_mul,MvPolynomial.eval_X,
      movingTwoSeed75,Sum.elim_inl]
    have he : labelPad74 ha (⟨p.1.val,h⟩ : Fin 2) = p.1 := rfl
    rw [he]
    by_cases h' : q.2 = p.2 <;> simp [h']
  · by_cases h' : p.2.val<2
    · simp only [movingTwoRows75,Matrix.of_apply,dif_neg h,dif_pos h',map_mul,
        MvPolynomial.eval_X,movingTwoSeed75,Sum.elim_inr]
      have he : labelPad74 hb (⟨p.2.val,h'⟩ : Fin 2) = p.2 := rfl
      rw [he]
      by_cases hq : q.1 = p.1 <;> simp [hq]
    · simp only [movingTwoRows75,Matrix.of_apply,dif_neg h,dif_neg h',map_mul,
        MvPolynomial.eval_X,movingTwoSeed75,twoMark_seed74,Sum.elim_inl,Sum.elim_inr]
      rw [pad_unpad74]

theorem movingTwo_eval_seed75 (ha : 2≤a) (hb : 2≤b) :
    (movingTwoRows75 (K:=K)).map (MvPolynomial.eval (movingTwoSeed75 ha hb)) = 1 := by
  ext p q
  rw [Matrix.map_apply,eval_moving_seed_entry75 ha hb]
  by_cases h : q=p
  · subst q
    simp
  · rw [Matrix.one_apply_ne (Ne.symm h)]
    by_cases h1 : q.1=p.1
    · have h2 : q.2 ≠ p.2 := fun h2 => h (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]

theorem movingTwo_det_nonzero75 (ha : 2≤a) (hb : 2≤b) :
    (movingTwoRows75 (a:=a) (b:=b) (K:=K)).det ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (movingTwoSeed75 (K:=K) ha hb)) h
  rw [map_zero,RingHom.map_det] at he
  change ((movingTwoRows75 (K:=K)).map (MvPolynomial.eval (movingTwoSeed75 ha hb))).det=0 at he
  rw [movingTwo_eval_seed75 ha hb,Matrix.det_one] at he
  exact one_ne_zero he
end
#print axioms movingTwo_det_nonzero75
end RectangularH3.Paper
