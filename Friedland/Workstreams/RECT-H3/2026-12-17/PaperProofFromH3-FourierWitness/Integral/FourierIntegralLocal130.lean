import FourierMinorOpen129
import Mathlib.Data.Fintype.CardEmbedding

/-! The actual one-coordinate geometry for the integral load case.
Every ordinary radial is retained. The only selected pure columns
for this one code coordinate are those of the q designated labels. -/
namespace RectangularH3.FortyEight.Mixed.Integral130
open Matrix MvPolynomial
open scoped BigOperators Matrix
noncomputable section
variable {a b c r q : ℕ}

abbrev PairRow (a b : ℕ) := Fin b × Fin a
abbrev TailCoords (a b q : ℕ) := Fin b × Fin (a-q)
abbrev Free (d : Fin b) := {j : Fin b // j ≠ d}
abbrev LocalIndex (r q : ℕ) (d : Fin b) := Fin r ⊕ (Fin q × Free d)

def firstHead (hq : q ≤ a) (j : Fin q) : Fin a := Fin.castLE hq j

def firstTail (hq : q ≤ a) (j : Fin (a-q)) : Fin a :=
  ⟨q+j.val,by omega⟩

private theorem tail_injective (hq : q ≤ a) : Function.Injective (firstTail hq) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  change q+i.val=q+j.val at h'
  omega

theorem tailCoords_exists (h : r ≤ (a-q)*b) :
    Nonempty (Fin r ↪ TailCoords a b q) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm b (a-q)] using h

def rowPair (g : Fin q ↪ Fin r) (d : Fin b) (hq : q ≤ a)
    (tail : Fin r ↪ TailCoords a b q) (t : Fin r) : PairRow a b := by
  classical
  exact if h : t ∈ Set.range g then (d,firstHead hq h.choose)
    else ((tail t).1,firstTail hq (tail t).2)

theorem rowPair_on_group (g : Fin q ↪ Fin r) (d : Fin b) (hq : q ≤ a)
    (tail : Fin r ↪ TailCoords a b q) (j : Fin q) :
    rowPair g d hq tail (g j) = (d,firstHead hq j) := by
  classical
  unfold rowPair
  have h : g j ∈ Set.range g := ⟨j,rfl⟩
  rw [dif_pos h]
  rw [show h.choose=j from g.injective h.choose_spec]

theorem rowPair_off_group (g : Fin q ↪ Fin r) (d : Fin b) (hq : q ≤ a)
    (tail : Fin r ↪ TailCoords a b q) {t : Fin r} (h : t ∉ Set.range g) :
    rowPair g d hq tail t = ((tail t).1,firstTail hq (tail t).2) := by
  classical
  simp only [rowPair,dif_neg h]

def localRow (g : Fin q ↪ Fin r) (d : Fin b) (hq : q ≤ a)
    (tail : Fin r ↪ TailCoords a b q) : LocalIndex r q d → PairRow a b
  | .inl t => rowPair g d hq tail t
  | .inr (j,u) => (u.val,firstHead hq j)

theorem localRow_injective (g : Fin q ↪ Fin r) (d : Fin b) (hq : q ≤ a)
    (tail : Fin r ↪ TailCoords a b q) :
    Function.Injective (localRow g d hq tail) := by
  classical
  intro x y h
  rcases x with t|⟨i,j⟩ <;> rcases y with u|⟨i',j'⟩
  · change rowPair g d hq tail t = rowPair g d hq tail u at h
    by_cases ht : t ∈ Set.range g
    · obtain ⟨k,rfl⟩ := ht
      rw [rowPair_on_group] at h
      by_cases hu : u ∈ Set.range g
      · obtain ⟨l,rfl⟩ := hu
        rw [rowPair_on_group] at h
        have e : k=l := Fin.ext (congrArg (fun p : PairRow a b => p.2.val) h)
        simp only [e]
      · rw [rowPair_off_group _ _ _ _ hu] at h
        have hh := congrArg (fun p : PairRow a b => p.2.val) h
        change k.val=q+(tail u).2.val at hh
        omega
    · rw [rowPair_off_group _ _ _ _ ht] at h
      by_cases hu : u ∈ Set.range g
      · obtain ⟨k,rfl⟩ := hu
        rw [rowPair_on_group] at h
        have hh := congrArg (fun p : PairRow a b => p.2.val) h
        change q+(tail t).2.val=k.val at hh
        omega
      · rw [rowPair_off_group _ _ _ _ hu] at h
        have hh : tail t=tail u := Prod.ext (congrArg (fun p : PairRow a b => p.1) h)
          (tail_injective hq (congrArg Prod.snd h))
        rw [tail.injective hh]
  · change rowPair g d hq tail t = (j'.val,firstHead hq i') at h
    by_cases ht : t ∈ Set.range g
    · obtain ⟨k,rfl⟩ := ht
      rw [rowPair_on_group] at h
      exact (j'.property (congrArg Prod.fst h).symm).elim
    · rw [rowPair_off_group _ _ _ _ ht] at h
      have hh := congrArg (fun p : PairRow a b => p.2.val) h
      change q+(tail t).2.val=i'.val at hh
      omega
  · change (j.val,firstHead hq i) = rowPair g d hq tail u at h
    by_cases hu : u ∈ Set.range g
    · obtain ⟨k,rfl⟩ := hu
      rw [rowPair_on_group] at h
      exact (j.property (congrArg Prod.fst h)).elim
    · rw [rowPair_off_group _ _ _ _ hu] at h
      have hh := congrArg (fun p : PairRow a b => p.2.val) h
      change i.val=q+(tail u).2.val at hh
      omega
  · change (j.val,firstHead hq i) = (j'.val,firstHead hq i') at h
    have hi : i=i' := Fin.ext (congrArg (fun p : PairRow a b => p.2.val) h)
    have hj : j=j' := Subtype.ext (congrArg Prod.fst h)
    rw [hi,hj]

def coordinateMarks (coords : Fin r → PairRow a b) : Marks r a b c → ℂ
  | .inl (t,.inl i) => if i=(coords t).2 then 1 else 0
  | .inl (t,.inr j) => if j=(coords t).1 then 1 else 0
  | .inr _ => 0

def localPolynomial (g : Fin q ↪ Fin r) (d : Fin b)
    (c : ℕ) : Matrix (PairRow a b) (LocalIndex r q d) (MvPolynomial (Marks r a b c) ℂ)
  | (j,i), .inl t => X (.inl (t,.inr j))*X (.inl (t,.inl i))
  | (j,i), .inr (l,u) => if j=u.val then X (.inl (g l,.inl i)) else 0

theorem local_eval_coordinate (g : Fin q ↪ Fin r) (d : Fin b) (hq : q≤a)
    (tail : Fin r ↪ TailCoords a b q)
    (row : PairRow a b) (col : LocalIndex r q d) :
    ((localPolynomial g d c).map (eval (coordinateMarks (c:=c) (rowPair g d hq tail)))) row col =
      if row=localRow g d hq tail col then 1 else 0 := by
  rcases row with ⟨j,i⟩
  rcases col with t|⟨l,u⟩
  · by_cases hj : j=(rowPair g d hq tail t).1 <;>
      by_cases hi : i=(rowPair g d hq tail t).2 <;>
      simp [localPolynomial,coordinateMarks,localRow,Prod.ext_iff,hj,hi]
  · by_cases hj : j=u.val <;> by_cases hi : i=firstHead hq l <;>
      simp [localPolynomial,coordinateMarks,localRow,Prod.ext_iff,hj,hi,rowPair_on_group]

theorem local_integral_witness (g : Fin q ↪ Fin r) (d : Fin b) (hq : q≤a)
    (h : r ≤ (a-q)*b) :
    ∃ z : Marks r a b c → ℂ,
      Function.Injective ((localPolynomial g d c).map (eval z)).mulVec := by
  classical
  obtain ⟨tail⟩ := tailCoords_exists h
  let z := coordinateMarks (c:=c) (rowPair g d hq tail)
  refine ⟨z,?_⟩
  intro u v huv
  funext t
  have hrow := congrFun huv (localRow g d hq tail t)
  have hv (w : LocalIndex r q d → ℂ) :
      ((localPolynomial g d c).map (eval z)).mulVec w (localRow g d hq tail t)=w t := by
    change (∑ i : LocalIndex r q d,
      ((localPolynomial g d c).map (eval z)) (localRow g d hq tail t) i * w i)=w t
    have hh (i : LocalIndex r q d) := local_eval_coordinate (c:=c)
      g d hq tail (localRow g d hq tail t) i
    rw [Finset.sum_eq_single t]
    · rw [hh,if_pos rfl,one_mul]
    · intro i _ hi
      have hn : localRow g d hq tail t ≠ localRow g d hq tail i :=
        fun e => hi ((localRow_injective g d hq tail) e).symm
      rw [hh,if_neg hn,zero_mul]
    · simp
  rw [hv u,hv v] at hrow
  exact hrow

#print axioms localRow_injective
#print axioms local_integral_witness
end
end RectangularH3.FortyEight.Mixed.Integral130
