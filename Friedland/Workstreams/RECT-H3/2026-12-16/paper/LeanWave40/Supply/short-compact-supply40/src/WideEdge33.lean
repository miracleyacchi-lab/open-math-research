import WideDecode33

/-! Rank-one annihilators realizing the normalized dual table, indexed
by b diagonal labels and m(b−1) edges. -/
namespace RectangularH3.Wide29.Poles
open scoped BigOperators
noncomputable section
variable {b m c : ℕ}

abbrev Tags (b m : ℕ) := Fin b ⊕ (Fin m × Fin (b-1))
def other (e : Fin (b-1)) : Fin b := ⟨e.val+1,by omega⟩

def tagX (hb : 0<b) (V : VT b m) : Tags b m → A m → ℂ
  | .inl j, .inl i =>
    if i=0 then -(if j=origin hb then 0 else (V (.inl j) 0)⁻¹) else 0
  | .inl _, .inr _ => 1
  | .inr (s,_), .inl i => if i=s.succ then 1 else 0
  | .inr (s,e), .inr _ => -V (.inl (other e)) s.succ

def tagY (hb : 0<b) (W : WT b m) : Tags b m → Fin b → ℂ
  | .inl j,l => if l=j then 1 else 0
  | .inr (s,e),l => (if l=other e then 1 else 0) -
    (if l=origin hb then W (.inr s) (other e)/W (.inr s) (origin hb) else 0)

theorem tags_derive (hb : 0<b) (V : VT b m) (W : WT b m) (T : ArrayT m b c)
    (hc : ∀ t k, ∑ j, (∑ i, T (i,j,k)*tagX hb V t i)*tagY hb W t j=0) :
    Diag hb V T ∧ Edge hb V W T := by
  have D (l j : Fin b) (k : Fin c) :
      ∑ i,T (i,j,k)*tagX hb V (.inl l) i =
      T (.inr 0,j,k) - T (.inl 0,j,k)*(if l=origin hb then 0 else (V (.inl l) 0)⁻¹) := by
    rw [Fintype.sum_sum_type]
    simp [tagX,mul_ite]; ring
  have hd : Diag hb V T := by
    intro j k
    have H := hc (.inl j) k
    simp [D,tagY,mul_ite] at H
    by_cases h : j=origin hb
    · simpa [h] using H
    · simpa [h,div_eq_mul_inv] using sub_eq_zero.mp H
  have E (s : Fin m) (e : Fin (b-1)) (j : Fin b) (k : Fin c) :
      ∑ i,T (i,j,k)*tagX hb V (.inr (s,e)) i =
      T (.inl s.succ,j,k)-V (.inl (other e)) s.succ*T (.inr 0,j,k) := by
    rw [Fintype.sum_sum_type]
    simp [tagX,mul_ite]; ring
  refine ⟨hd,?_⟩
  intro s j k hj
  have hv : j.val≠0 := by intro h;exact hj (Fin.ext h)
  let e : Fin (b-1) := ⟨j.val-1,by omega⟩
  have he : other e=j := Fin.ext (by simp [other,e];omega)
  have H := hc (.inr (s,e)) k
  have h₀ : T (.inr 0,origin hb,k)=0 := by rw [hd,if_pos rfl]
  simp [E,tagY,he,mul_sub,mul_ite,Finset.sum_sub_distrib,h₀] at H
  rw [sub_eq_zero.mp H]
  ring

#print axioms tags_derive
end
end RectangularH3.Wide29.Poles
