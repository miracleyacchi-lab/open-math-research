import FifthFourCauchy

namespace RectangularH3.OneSided.Many.Fifth.Four
open scoped BigOperators
noncomputable section
variable {n : ℕ}

def Regular (hn : 3≤n) (u : Fin 2) (f : DF n) : Prop :=
  ∀ i, markFirst (param hn (g hn (recv u i))) (some (recv u i)) f=0

theorem old_regular (hn : 3≤n) (u : Fin 2) (f : DF n) (h : Regular hn u f)
    (i : Fin n) (hi : i ≠ atTwo hn) : f (recv 0 i)+f (recv 1 i)=0 := by
  have he := h i
  rw [reg_eq,if_neg (fun e => hi e.2),add_zero] at he
  exact he

theorem shared_else (hn : 3≤n) (x y : DF n) (hx : Regular hn 0 x) (hy : Regular hn 1 y)
    (hz : ∀ i, x (old 2 i)+y (old 2 i)=0) (p : P n)
    (h0 : p ≠ recv 0 (atTwo hn)) (h1 : p ≠ recv 1 (atTwo hn)) (hg : g hn p=2) :
    sharedDot (Y hn p) (x+y)=0 := by
  rcases p with ⟨u|d,i⟩|⟨u⟩|u
  · have hi : i≠atTwo hn := by
      intro he
      subst i
      fin_cases u
      · exact h0 rfl
      · exact h1 rfl
    rw [regular,if_neg (fun e => hi e.2),add_zero]
    simp only [Pi.add_apply]
    rw [add_add_add_comm,old_regular hn 0 x hx i hi,old_regular hn 1 y hy i hi,add_zero]
  · change rot i d=2 at hg
    change sharedDot (pAxis (old (rot i d) i)) (x+y)=0
    rw [hg,TailActual.dot_axis]
    exact hz i
  · have h := congrArg Fin.val hg
    change u.val=2 at h
    omega
  · cases u with
    | inl u =>
      have h := congrArg Fin.val hg
      change u.val=2 at h
      omega
    | inr e => exact Fin.elim0 e

theorem shared_cross (hn : 3≤n) (x y : DF n) (hx : Regular hn 0 x) (hy : Regular hn 1 y)
    (hz : ∀ i, x (old 2 i)+y (old 2 i)=0)
    (hxy : markFirst (param hn 2) none (x+y)=0)
    (h₀ : x (rem 0)=0) (h₁ : y (rem 1)=0) : x (rem 1)-y (rem 0)=0 := by
  let i := atTwo hn
  let p : P n := recv 0 i
  let q : P n := recv 1 i
  let w := fun z => if g hn z=2 then sharedDot (Y hn z) (x+y) else 0
  have hpq : p ≠ q := by simp [p,q]
  have hm : ∑ z∈({p,q} : Finset (P n)), w z = ∑ z, w z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
    unfold w
    split
    · exact shared_else hn x y hx hy hz a ha.1 ha.2 ‹_›
    · rfl
  rw [minus] at hxy
  change -(∑ z, w z)=0 at hxy
  rw [←hm,Finset.sum_pair hpq] at hxy
  dsimp only [w,p,q,i] at hxy
  rw [shared_g,shared_g,if_pos rfl,if_pos rfl,regular,regular] at hxy
  have hx' := hx i
  have hy' := hy i
  dsimp only [i] at hx' hy'
  rw [reg_eq] at hx' hy'
  simp only [zero_ne_one, false_and,true_and, ↓reduceIte,add_zero,Pi.add_apply,h₀,h₁,
    zero_add] at hx' hy' hxy
  linear_combination -hxy - 2 * hx' - 2 * hy'

theorem pair_end (hn : 3≤n) (u : Fin 2) (f : DF n)
    (hcore : ∀ p, f (.inl p)=0) (hrem : ∀ a, f (rem a)=0)
    (h : markFirst (param hn (keep u)) none f=0) :
    f (pair 0)+f (pair 1)=0 := by
  rw [minus,Finset.sum_eq_single (pair u)] at h
  · change -(if keep u=keep u then sharedDot (pAxis (pair 0)+pAxis (pair 1)) f else 0)=0 at h
    rw [if_pos rfl,neg_eq_zero,plus,TailActual.dot_axis,TailActual.dot_axis] at h
    exact h
  · intro z _ hz
    split
    · rename_i hg
      rcases z with ⟨v|d,i⟩|⟨v⟩|v
      · rw [regular,hcore,hcore,hrem,hrem]
        simp
      · change sharedDot (pAxis (old (rot i d) i)) f=0
        rw [TailActual.dot_axis,hcore]
      · exact (hz (congrArg pair (keep_inj (show keep v=keep u from hg)))).elim
      · cases v with
        | inl v =>
          change sharedDot (pAxis (rem v)) f=0
          rw [TailActual.dot_axis,hrem]
        | inr e => exact Fin.elim0 e
    · rfl
  · simp

#print axioms shared_cross
#print axioms pair_end
end
end RectangularH3.OneSided.Many.Fifth.Four
