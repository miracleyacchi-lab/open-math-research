import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! Acyclicity of the incidence graph of one residue in the polynomial
bin arrangement. Counting a whole touched column gives some off-diagonal
terms, but no directed cycle is possible. -/
namespace RectangularH3.Four.Bins
noncomputable section
variable {k l m : ℕ}
abbrev Cell (k l : ℕ) := Fin k × Fin l

def pos (x : Cell k l) : ℕ := l*x.1.val+x.2.val

def Touch (m l j : ℕ) (p : Fin k) : Prop := ∃ i : Fin l, pos (p,i)/m=j

def Link (m : ℕ) (x y : Cell k l) : Prop :=
  x≠y ∧ pos x%m=pos y%m ∧ Touch m l (pos x/m) y.1

theorem col_lt {x y : Cell k l} (h : x.1 < y.1) : pos x < pos y := by
  have he := Nat.mul_le_mul_left l (show x.1.val+1≤y.1.val from h)
  rw [Nat.mul_add,Nat.mul_one] at he
  unfold pos
  omega

theorem pos_inj : Function.Injective (pos (k:=k) (l:=l)) := by
  intro x y he
  have hc : x.1=y.1 := by
    rcases lt_trichotomy x.1 y.1 with h|h|h
    · exact (ne_of_lt (col_lt (x:=x) (y:=y) h) he).elim
    · exact h
    · exact (ne_of_lt (col_lt (x:=y) (y:=x) h) he.symm).elim
  apply Prod.ext hc
  unfold pos at he
  rw [hc] at he
  exact Fin.ext (Nat.add_left_cancel he)

theorem same_bin {a b : ℕ} (hm : 0<m) (he : a/m=b/m) : a<b+m := by
  have ha := Nat.mod_add_div a m
  have hb := Nat.mod_add_div b m
  rw [he] at ha
  have := Nat.mod_lt a hm
  omega

theorem link_close (hm : 0<m) (hl : l≤m) {x y : Cell k l} (h : Link m x y) :
    pos y<pos x+2*m ∧ pos x<pos y+2*m := by
  obtain ⟨r,he⟩ := h.2.2
  have ha := same_bin hm he
  have hb := same_bin hm he.symm
  simp only [pos] at ha hb ⊢
  omega

theorem next_term {a b : ℕ} (ha : a<b) (hb : b<a+2*m) (he : a%m=b%m) : b=a+m := by
  have ha' := Nat.mod_add_div a m
  have hb' := Nat.mod_add_div b m
  have hg : a/m<b/m := by
    by_contra! h
    have := Nat.mul_le_mul_left m h
    omega
  have hf : b/m<a/m+2 := by
    by_contra! h
    have hx := Nat.mul_le_mul_left m h
    rw [Nat.mul_add,Nat.mul_two] at hx
    omega
  rw [show b/m=a/m+1 by omega,Nat.mul_add,Nat.mul_one] at hb'
  omega

theorem one_way (hm : 0<m) (hl : l≤m) {x y : Cell k l} (h : Link m x y)
    (he : pos x<pos y) : ¬Link m y x := by
  intro h'
  have hn := next_term he (link_close hm hl h).1 h.2.1
  have hc : x.1<y.1 := by
    rcases lt_trichotomy x.1 y.1 with hxy|hxy|hxy
    · exact hxy
    · unfold pos at hn
      rw [hxy] at hn
      omega
    · exact (not_lt_of_ge he.le (col_lt (x:=y) (y:=x) hxy)).elim
  obtain ⟨r,hr⟩ := h.2.2
  obtain ⟨s,hs⟩ := h'.2.2
  have hc' := col_lt (x:=(x.1,s)) (y:=(y.1,r)) hc
  have ho : pos (x.1,s) / m ≤ pos (y.1,r) / m := Nat.div_le_div_right hc'.le
  rw [hs,hr,hn,Nat.add_div_right _ hm] at ho
  omega

theorem no_cycle (hm : 0<m) (hl : l≤m) (S : Finset (Cell k l))
    (step : ∀ x∈S, ∃ y∈S, Link m x y) : S=∅ := by
  classical
  by_contra h
  obtain ⟨x,hx,high⟩ := S.exists_max_image pos (Finset.nonempty_iff_ne_empty.mpr h)
  obtain ⟨y,hy,hlk⟩ := step x hx
  let B := S.filter (fun a => ∃ b∈S, Link m a b ∧ pos b<pos a)
  have hn : B.Nonempty := by
    refine ⟨x,Finset.mem_filter.mpr ⟨hx,y,hy,hlk,lt_of_le_of_ne (high y hy) ?_⟩⟩
    exact fun he => hlk.1 (pos_inj he.symm)
  obtain ⟨a,ha,low⟩ := B.exists_min_image pos hn
  obtain ⟨ham,b,hb,hab,hba⟩ := Finset.mem_filter.mp ha
  obtain ⟨c,hc,hbc⟩ := step b hb
  have hcb : pos b<pos c := by
    rcases lt_trichotomy (pos b) (pos c) with hh|hh|hh
    · exact hh
    · exact (hbc.1 (pos_inj hh)).elim
    · have hb' : b∈B := Finset.mem_filter.mpr ⟨hb,c,hc,hbc,hh⟩
      exact (not_lt_of_ge (low b hb') hba).elim
  have he : a=c := pos_inj ((next_term hba (link_close hm hl hab).2 hab.2.1.symm).trans
    (next_term hcb (link_close hm hl hbc).1 hbc.2.1).symm)
  subst c
  exact one_way hm hl hbc hba hab

#print axioms one_way
#print axioms no_cycle
end
end RectangularH3.Four.Bins
